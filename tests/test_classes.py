"""Ordinary classes, @rule, deque, Counter, library contracts and the other additions of 0.8.0:
correct programs that must be proved, and wrong ones that must be refused."""
import subprocess
import sys

import pytest
from util import HEADER, check

TOP = "from collections import Counter, deque\nfrom collections.abc import Iterable, Mapping, Sequence, Hashable\n"
BOX = """
class Box:
    @verify
    def __init__(self, n: int) -> None:
        requires(n >= 0)
        ensures(self.n == n)
        self.n = n
        self.items: list[int] = []

    @rule
    def ok(self) -> bool:
        return self.n >= 0

    @verify
    def add(self, k: int) -> None:
        requires(k >= 0)
        modifies(self)
        ensures(self.n == old(self.n) + k)
        self.n += k
"""


def init(body, extra="", post=""):
    return f"class A:\n    @verify\n    def __init__(self, x: int, ys: list[int]) -> None:\n{post}" + "".join(f"        {l}\n" for l in body.split("\n")) + extra


GOOD = {
    "object is made and changed": BOX + "@verify\ndef f() -> int:\n    ensures(lambda r: r == 5)\n    b = Box(2)\n    b.add(3)\n    return b.n",
    "rule is known for parameters": BOX + "@verify\ndef f(b: Box) -> None:\n    assert b.n >= 0",
    "rule is known inside containers": BOX + "@verify\ndef f(bs: list[Box], d: dict[str, Box], o: Box | None) -> None:\n    if bs:\n        assert bs[0].n >= 0\n    if 'a' in d:\n        assert d['a'].n >= 0\n    if o is not None:\n        assert o.n >= 0",
    "rule is known for results": BOX + "@trusted\ndef g() -> Box:\n    return Box(1)\n@verify\ndef f() -> None:\n    b = g()\n    assert b.n >= 0",
    "rule on a dataclass": "@dataclass\nclass P:\n    n: int\n    @rule\n    def ok(self) -> bool:\n        return self.n > 0\n@verify\ndef f(p: P) -> P:\n    return P(p.n + 1)",
    "rule after an exception": BOX.replace("self.n += k", "self.n += k") + "    @verify\n    def take(self, k: int) -> None:\n        modifies(self)\n        raises(ValueError, k > self.n)\n        if k > self.n:\n            raise ValueError()\n        self.n = max(self.n - k, 0)\n@verify\ndef f(b: Box) -> None:\n    modifies(b)\n    try:\n        b.take(3)\n    except ValueError:\n        assert b.n >= 0",
    "validation before the fields are set": init("if x < 0:\n    raise ValueError()\nself.x = x", post="        raises(ValueError, x < 0)\n        ensures(self.x >= 0)\n"),
    "field uses an earlier field": init("self.x = x\nself.y: int = self.x + 1", post="        ensures(self.y == x + 1)\n"),
    "method call after all fields": init("self.x = x\nself.up()", "    @verify\n    def up(self) -> None:\n        modifies(self)\n        ensures(self.x == old(self.x) + 1)\n        self.x += 1\n", "        ensures(self.x == x + 1)\n"),
    "property": BOX + "    @property\n    @verify\n    def twice(self) -> int:\n        ensures(lambda r: r == 2 * self.n)\n        return 2 * self.n\n@verify\ndef f(b: Box) -> int:\n    ensures(lambda r: r >= 0)\n    return b.twice",
    "spec property": BOX + "    @property\n    @spec\n    def twice(self) -> int:\n        return 2 * self.n\n@verify\ndef f(b: Box) -> int:\n    ensures(lambda r: r == b.twice)\n    return b.n + b.n",
    "static method": BOX + "    @staticmethod\n    @verify\n    def one() -> int:\n        ensures(lambda r: r == 1)\n        return 1\n    @verify\n    def two(self) -> int:\n        ensures(lambda r: r == 2)\n        return self.one() + Box.one()",
    "len and in": BOX + "    @verify\n    def __len__(self) -> int:\n        ensures(lambda r: r == len(self.items))\n        return len(self.items)\n    @verify\n    def __contains__(self, k: int) -> bool:\n        ensures(lambda r: r == (k in self.items))\n        return k in self.items\n@verify\ndef f(b: Box) -> None:\n    n = len(b)\n    if 3 in b:\n        assert n > 0",
    "fields annotated in the class": "class A:\n    n: int\n    @verify\n    def __init__(self) -> None:\n        ensures(self.n == 0)\n        self.n = 0 + 0",
    "deque": "@verify\ndef f(xs: list[int]) -> int:\n    requires(len(xs) > 0)\n    ensures(lambda r: r == xs[0])\n    q = deque(xs)\n    q.append(1)\n    x = q.popleft()\n    assert len(q) == len(xs)\n    q.appendleft(x)\n    assert q[0] == x and list(q) == xs + [1]\n    return x",
    "deque loop": "@verify\ndef f(xs: list[int]) -> int:\n    ensures(lambda r: r == len(xs))\n    q = deque(xs)\n    n = 0\n    while q:\n        invariant(n + len(q) == len(xs))\n        decreases(len(q))\n        q.pop()\n        n += 1\n    return n",
    "deque inside a class": "class Q:\n    @verify\n    def __init__(self) -> None:\n        self.q: deque[int] = deque()\n    @verify\n    def put(self, x: int) -> None:\n        modifies(self)\n        ensures(len(self.q) == len(old(self.q)) + 1 and self.q[-1] == x)\n        self.q.append(x)",
    "Counter": "@verify\ndef f(xs: list[str], w: str) -> int:\n    ensures(lambda r: r == xs.count(w))\n    c = Counter(xs)\n    return c[w]",
    "dict of a Counter": "@verify\ndef f(ws: list[str]) -> dict[str, int]:\n    ensures(lambda r: all(w in r and r[w] == ws.count(w) for w in ws) and all(w in ws for w in r))\n    return dict(Counter(ws))",
    "Counter counts up": "@verify\ndef f() -> None:\n    c: Counter[str] = Counter()\n    c['a'] += 1\n    c['a'] += 1\n    assert c['a'] == 2 and c['b'] == 0 and 'b' not in c",
    "most_common": "@verify\ndef f(xs: list[int]) -> None:\n    top = Counter(xs).most_common(2)\n    if len(top) == 2:\n        assert top[0][1] >= top[1][1] and top[0][0] in xs and top[1][1] == xs.count(top[1][0])",
    "abstract types": "@verify\ndef f(xs: Sequence[int], ys: Iterable[int], d: Mapping[str, int]) -> list[int]:\n    ensures(lambda r: len(r) == len(xs) + len(ys))\n    n = d.get('a', 0)\n    return xs + ys",
    "bound type parameter": "@verify\ndef f[T: Hashable](xs: Sequence[T]) -> set[T]:\n    ensures(lambda r: all(x in r for x in xs))\n    return set(xs)",
    "truth of lists": "@verify\ndef f(xs: list[int], s: str) -> int:\n    if xs and xs[0] > 0 and s:\n        return xs[0]\n    if not xs or not s:\n        return 0\n    assert len(s) > 0\n    return xs[-1]",
    "views": "@verify\ndef f(d: dict[str, int]) -> None:\n    if 3 in d.values():\n        assert len(d) > 0\n    if ('a', 1) in d.items():\n        assert d['a'] == 1\n    if 'b' in d.keys():\n        assert 'b' in d\n        assert d['b'] in d.values()",
    "list of a dict": "@verify\ndef f(d: dict[str, int]) -> list[str]:\n    ensures(lambda r: len(r) == len(d) and all(k in d for k in r))\n    return list(d)",
    "comprehension over a dict": "@verify\ndef f(d: dict[str, int], t: int) -> list[str]:\n    ensures(lambda r: all(k in d and d[k] < t for k in r) and all(implies(d[k] < t, k in r) for k in d))\n    return sorted(k for k, v in d.items() if v < t)",
    "comprehension over values": "@verify\ndef f(d: dict[str, int]) -> list[int]:\n    ensures(lambda r: len(r) == len(d) and all(d[k] + 1 in r for k in d))\n    return [v + 1 for v in d.values()]",
    "comprehension over a set": "@verify\ndef f(s: set[int]) -> list[int]:\n    ensures(lambda r: len(r) == len(s) and all(2 * x in r for x in s))\n    return [2 * x for x in s]",
    "setdefault": "@verify\ndef f(k: str, x: int) -> None:\n    d: dict[str, list[int]] = {}\n    d.setdefault(k, []).append(x)\n    d.setdefault(k, []).append(x)\n    assert d[k] == [x, x]\n    e = {'a': 1}\n    y = e.setdefault('a', 5)\n    assert y == 1 and e == {'a': 1}",
    "update": "@verify\ndef f() -> None:\n    d = {1: 1, 2: 2}\n    d.update({2: 3, 4: 4})\n    assert d[1] == 1 and d[2] == 3 and 4 in d and len(d) <= 4\n    s = {1}\n    s.update([2, 3])\n    assert 3 in s and 1 in s",
    "reversed slice": "@verify\ndef f(xs: list[int]) -> list[int]:\n    ensures(lambda r: r == xs[::-1] and r[::-1] == xs)\n    return xs[::-1]",
    "variable step": "@verify\ndef f(xs: list[int], k: int) -> int:\n    requires(k > 0)\n    n = 0\n    for i in range(0, len(xs), k):\n        invariant(n >= 0)\n        n += 1\n    return n",
    "string methods": "@verify\ndef f(s: str) -> list[str]:\n    ensures(lambda r: r == s.strip().split(','))\n    t = s.strip()\n    assert len(t) <= len(s)\n    if t.isdigit():\n        assert len(t) > 0\n    parts = t.split(',')\n    assert parts[0] == parts[0]\n    return parts",
    "join": "@verify\ndef f(xs: list[str]) -> str:\n    ensures(lambda r: r == ', '.join(xs))\n    assert ', '.join([]) == ''\n    return ', '.join(xs)",
    "int of text": "@verify\ndef f(s: str) -> int:\n    try:\n        return int(s)\n    except ValueError:\n        return 0",
    "forall over text": "@verify\ndef f(ws: list[str]) -> dict[str, int]:\n    ensures(lambda r: forall(lambda w: (w in r) == (w in ws)))\n    d: dict[str, int] = {}\n    for i in range(len(ws)):\n        invariant(forall(lambda w: (w in d) == (w in ws[:i])))\n        d[ws[i]] = i\n    return d",
    "math": "import math\nfrom math import gcd\n@verify\ndef f(n: int) -> int:\n    requires(n > 0)\n    ensures(lambda r: r * r <= n)\n    g = gcd(n, 1)\n    assert g > 0\n    return math.isqrt(n)",
    "bisect": "from bisect import bisect_left\n@verify\ndef f(xs: list[int], x: int) -> bool:\n    requires(all(xs[i] <= xs[j] for j in range(len(xs)) for i in range(j)))\n    ensures(lambda r: r == (x in xs))\n    i = bisect_left(xs, x)\n    return i < len(xs) and xs[i] == x",
    "heapq": "from heapq import heappush, heappop\n@verify\ndef f() -> None:\n    h: list[int] = []\n    heappush(h, 3)\n    heappush(h, 1)\n    a = heappop(h)\n    assert a == 1",
    "random": "import random\n@verify\ndef f(xs: list[str]) -> str:\n    requires(len(xs) > 0)\n    ensures(lambda r: r in xs)\n    n = random.randint(1, 6)\n    assert n < 7\n    return random.choice(xs)",
}  # fmt: skip

BAD = [
    # ---- __init__
    ("field not set", init("self.x = x\nif x > 0:\n    self.y: int = 1"), "supported|has no field"),
    ("field set only in a branch", "class A:\n    n: int\n    @verify\n    def __init__(self, x: int) -> None:\n        if x > 0:\n            self.n = x", "before all its fields are set"),
    ("field never set", "class A:\n    n: int\n    @verify\n    def __init__(self) -> None:\n        pass", "does not set self.n"),
    ("field read too early", init("self.y: int = self.x\nself.x = x"), "before all its fields are set"),
    ("method called too early", init("self.up()\nself.x = x", "    @verify\n    def up(self) -> None:\n        pass\n"), "before all its fields are set"),
    ("early return", init("if x > 0:\n    return\nself.x = x"), "return` in __init__"),
    ("shares a list of the caller", init("self.ys = ys"), "alias|belongs to"),
    ("wrong promise", init("self.x = x", post="        ensures(self.x == x + 1)\n"), "postcondition"),
    ("requires of init", BOX + "@verify\ndef f() -> None:\n    b = Box(-1)", "precondition"),
    ("init that recurses for ever", "class A:\n    @verify\n    def __init__(self, n: int) -> None:\n        ensures(False)\n        a = A(n)\n        self.n = n", "decreases|terminat"),
    ("init recurses through a method", "class A:\n    @verify\n    def __init__(self, n: int) -> None:\n        ensures(False)\n        self.n = n\n        self.go()\n    @verify\n    def go(self) -> None:\n        ensures(False)\n        a = A(1)", "decreases|terminat"),
    ("init not verified", "class A:\n    def __init__(self) -> None:\n        self.n = 0\n    @verify\n    def f(self) -> int:\n        return 1 // 0", "is not checked"),
    ("no init", "class A:\n    @verify\n    def f(self) -> int:\n        return 1 // 0", "is not checked"),
    ("wrong type for a field", init("self.x: str = 'a'\nself.x = 3"), "expected str"),
    ("unclear type", init("self.x = [1]"), "is not clear"),
    ("private name", init("self.__x = x"), "two underscores"),
    ("field and method", init("self.x = x\nself.go = 1", "    @verify\n    def go(self) -> None:\n        pass\n"), "both a field and a method"),
    ("inheritance", "class B:\n    pass\nclass A(B):\n    @verify\n    def __init__(self) -> None:\n        self.n = 0", "is not checked"),
    ("own equality", "class A:\n    @verify\n    def __init__(self) -> None:\n        self.n = 0\n    def __eq__(self, o):\n        return True", "is not checked"),
    ("object in a contract", BOX + "@verify\ndef f() -> int:\n    ensures(lambda r: r == Box(1).n)\n    return 1", "cannot be used in spec"),
    # ---- identity
    ("== is identity", BOX + "@verify\ndef f() -> bool:\n    ensures(lambda r: r)\n    a = Box(1)\n    b = Box(1)\n    return a.n == 1 and a == b", "same object"),
    ("identity in a list", BOX + "@verify\ndef f(a: Box, bs: list[Box]) -> bool:\n    return a in bs", "same object"),
    ("identity of lists", BOX + "@verify\ndef f(a: list[Box], b: list[Box]) -> bool:\n    return a == b", "same object"),
    ("identity in a dataclass", BOX + "@dataclass\nclass W:\n    b: Box\n@verify\ndef f(a: W, b: W) -> bool:\n    return a == b", "same object"),
    ("identity in index", BOX + "@verify\ndef f(a: Box, bs: list[Box]) -> int:\n    return bs.count(a)", "same object"),
    ("object as a key", BOX + "@verify\ndef f(d: dict[Box, int]) -> int:\n    return 1", "mutable"),
    ("positional pattern", BOX + "@verify\ndef f(b: Box) -> int:\n    match b:\n        case Box(n, items):\n            return n\n    return 0", "named in a pattern"),
    ("truth of an object with len", BOX + "    @verify\n    def __len__(self) -> int:\n        ensures(lambda r: r >= 0)\n        return 0\n@verify\ndef f(b: Box) -> bool:\n    ensures(lambda r: r)\n    return True if b else False", "__len__"),
    ("negative len", BOX + "    @verify\n    def __len__(self) -> int:\n        return -1\n@verify\ndef f(b: Box) -> int:\n    return len(b)", "negative"),
    ("len without a method", BOX + "@verify\ndef f(b: Box) -> int:\n    return len(b)", "needs a method __len__"),
    ("in with a side effect", BOX + "    @verify\n    def __contains__(self, k: int) -> bool:\n        modifies(self)\n        self.n = k\n        return True\n@verify\ndef f(b: Box) -> bool:\n    return 3 in b", "modifies"),
    # ---- rules
    ("init breaks the rule", BOX.replace("        requires(n >= 0)\n", ""), "@rule"),
    ("method breaks the rule", BOX.replace("        requires(k >= 0)\n", ""), "@rule"),
    ("rule broken from outside", BOX + "@verify\ndef f(b: Box) -> None:\n    modifies(b)\n    b.n = -1", "@rule"),
    ("rule broken before a call", BOX + "@verify\ndef f(b: Box) -> None:\n    modifies(b)\n    b.n = -1\n    b.add(1)\n    b.n = 1", "@rule"),
    ("rule broken in a list", BOX + "@verify\ndef g(bs: list[Box]) -> None:\n    pass\n@verify\ndef f(b: Box) -> None:\n    bs = [Box(1)]\n    bs[0].n = -1\n    g(bs)", "@rule"),
    ("rule broken in a dict value", BOX + "@verify\ndef f() -> dict[str, Box]:\n    d = {'a': Box(1)}\n    d['a'].n = -1\n    return d", "@rule"),
    ("rule broken in an optional", BOX + "@verify\ndef f() -> Box | None:\n    b = Box(1)\n    b.n = -1\n    return b", "@rule"),
    ("rule broken in a tuple", BOX + "@verify\ndef f() -> tuple[int, Box]:\n    b = Box(1)\n    b.n = -1\n    return (1, b)", "@rule"),
    ("rule broken in a field", BOX + "@dataclass\nclass W:\n    b: Box\n@verify\ndef f() -> W:\n    b = Box(1)\n    b.n = -1\n    return W(b)", "@rule"),
    ("dataclass breaks its rule", "@dataclass\nclass P:\n    n: int\n    @rule\n    def ok(self) -> bool:\n        return self.n > 0\n@verify\ndef f() -> P:\n    return P(0)", "@rule"),
    ("rule broken when raising", BOX + "    @verify\n    def bad(self) -> None:\n        modifies(self)\n        raises(ValueError, True)\n        self.n = -1\n        raise ValueError()", "@rule"),
    ("rule not assumed in a loop", BOX + "@verify\ndef f(b: Box) -> None:\n    modifies(b)\n    for i in range(3):\n        b.n = b.n - 1", "@rule"),
    ("rule with a parameter", BOX.replace("def ok(self)", "def ok(self, k: int)"), "no parameters"),
    ("rule that is no bool", BOX.replace("def ok(self) -> bool", "def ok(self) -> int"), "has to return bool"),
    ("rule in a class that contains itself", "@dataclass\nclass T:\n    n: int\n    kids: list[T]\n    @rule\n    def ok(self) -> bool:\n        return self.n > 0\n@verify\ndef f(t: T) -> None:\n    pass", "contains itself"),
    # ---- properties and static methods
    ("property wrong", BOX + "    @property\n    @verify\n    def twice(self) -> int:\n        ensures(lambda r: r == 2 * self.n)\n        return self.n", "postcondition"),
    ("property that changes something", BOX + "    @property\n    @verify\n    def twice(self) -> int:\n        modifies(self)\n        self.n = 1\n        return 1", "cannot modify"),
    ("property called", BOX + "    @property\n    @verify\n    def twice(self) -> int:\n        return 1\n@verify\ndef f(b: Box) -> int:\n    return b.twice()", "without parentheses"),
    ("method without parentheses", BOX + "@verify\ndef f(b: Box) -> int:\n    return b.add", "parentheses"),
    ("static method not checked", BOX + "    @staticmethod\n    def one() -> int:\n        return 1\n@verify\ndef f() -> int:\n    return Box.one()", "not a @staticmethod"),
    ("instance method through the class", BOX + "@verify\ndef f() -> None:\n    Box.add(1)", "not a @staticmethod"),
    ("init called again", BOX + "@verify\ndef f(b: Box) -> None:\n    modifies(b)\n    b.__init__(3)", "cannot be called directly"),
    # ---- deque and Counter
    ("deque is not a list", "@verify\ndef f(xs: list[int]) -> bool:\n    ensures(lambda r: r)\n    return deque(xs) == xs", "incompatible"),
    ("deque where a list is needed", "@verify\ndef f(xs: list[int]) -> list[int]:\n    return deque(xs)", "expected list"),
    ("deque slice", "@verify\ndef f(q: deque[int]) -> None:\n    x = q[1:]", "no slices"),
    ("deque sort", "@verify\ndef f(q: deque[int]) -> None:\n    modifies(q)\n    q.sort()", "not supported"),
    ("deque plus", "@verify\ndef f(q: deque[int]) -> None:\n    r = q + q", "expected int"),
    ("empty popleft", "@verify\ndef f(q: deque[int]) -> int:\n    modifies(q)\n    return q.popleft()", "may be empty"),
    ("deque order", "@verify\ndef f(q: deque[int]) -> None:\n    requires(len(q) == 2)\n    modifies(q)\n    a = q.popleft()\n    assert a == q[0]", "assertion"),
    ("deque appendleft order", "@verify\ndef f() -> None:\n    q = deque([1])\n    q.appendleft(2)\n    assert q[0] == 1", "assertion"),
    ("deque maxlen", "@verify\ndef f() -> None:\n    q: deque[int] = deque([1, 2], maxlen=1)\n    assert len(q) == 2", "keyword"),
    ("deque changed while iterating", "@verify\ndef f(q: deque[int]) -> None:\n    modifies(q)\n    for x in q:\n        q.append(x)", "iterated"),
    ("deque copy shares", "@verify\ndef f(xs: list[list[int]]) -> deque[list[int]]:\n    return deque(xs)", "shallow|alias"),
    ("deque two names", "@verify\ndef f() -> None:\n    a = deque([1])\n    b = a\n    a.append(2)\n    assert len(b) == 1", "handed over"),
    ("Counter compared", "@verify\ndef f(a: Counter[str], b: Counter[str]) -> bool:\n    return a == b", "cannot be compared"),
    ("Counter compared inside a list", "@verify\ndef f(a: list[Counter[str]], b: list[Counter[str]]) -> bool:\n    ensures(lambda r: r == (a == b))\n    return True", "cannot be compared"),
    ("dict of a Counter raises for absent keys", "@verify\ndef f(ws: list[str]) -> int:\n    d = dict(Counter(ws))\n    return d['a']", "may not be in the dict"),
    ("Counter get of an absent key", "@verify\ndef f(c: Counter[str]) -> None:\n    x = c['a']\n    assert 'a' in c", "assertion"),
    ("Counter reading adds nothing", "@verify\ndef f() -> None:\n    c: Counter[str] = Counter()\n    x = c['a']\n    assert len(c) == 1", "assertion"),
    ("most_common of ties", "@verify\ndef f(xs: list[int]) -> None:\n    requires(xs == [1, 2])\n    t = Counter(xs).most_common(1)\n    assert t[0][0] == 1", "assertion"),
    ("most_common wrong order", "@verify\ndef f(xs: list[int]) -> None:\n    t = Counter(xs).most_common()\n    if len(t) > 1:\n        assert t[0][1] > t[1][1]", "assertion"),
    ("most_common in a contract", "@verify\ndef f(c: Counter[str]) -> list[tuple[str, int]]:\n    ensures(lambda r: r == c.most_common())\n    return c.most_common()", "single value"),
    ("most_common negative", "@verify\ndef f(c: Counter[str], k: int) -> None:\n    x = c.most_common(k)", "may be negative"),
    # ---- other additions
    ("value of and/or", "@verify\ndef f(xs: list[int], ys: list[int]) -> list[int]:\n    return xs or ys", "must be bool"),
    ("truth of a list", "@verify\ndef f(xs: list[int]) -> int:\n    if xs or True:\n        return xs[0]\n    return 0", "index"),
    ("truth protects only later parts", "@verify\ndef f(xs: list[int]) -> bool:\n    if xs[0] > 0 and xs:\n        return True\n    return False", "index"),
    ("wrong side of or", "@verify\ndef f(xs: list[int]) -> bool:\n    if xs or xs[0] > 0:\n        return True\n    return False", "index"),
    ("update shares values", "@verify\ndef f(d: dict[int, list[int]], e: dict[int, list[int]]) -> None:\n    modifies(d)\n    d.update(e)", "alias"),
    ("extend shares items", "@verify\ndef f(q: deque[list[int]], e: list[list[int]]) -> None:\n    modifies(q)\n    q.extend(e)", "alias"),
    ("pair from two lists", "@verify\ndef f(a: list[list[int]], b: list[list[int]]) -> None:\n    for p in zip(a, b):\n        q = p", "share mutable values with `a` and `b`"),
    ("tested function and rules", BOX + "@tested\ndef g(b: Box) -> int:\n    ensures(lambda r: r > 0)\n    return 1\n@verify\ndef f(b: Box) -> int:\n    return g(b)", "does not check rules"),
    ("order of a dict", "@verify\ndef f(d: dict[str, int]) -> bool:\n    ensures(lambda r: r)\n    return list(d) == list(d)", "postcondition"),
    ("order of a dict in a contract", "@verify\ndef f(d: dict[str, int]) -> list[str]:\n    ensures(lambda r: r == list(d))\n    return list(d)", "any order"),
    ("order of a comprehension", "@verify\ndef f(s: set[int]) -> bool:\n    ensures(lambda r: r)\n    return [x for x in s] == [x for x in s]", "postcondition"),
    ("order of a comprehension in a contract", "@verify\ndef f(s: set[int]) -> list[int]:\n    ensures(lambda r: r == [x for x in s])\n    return [x for x in s]", "no single value"),
    ("ties of a comprehension in a contract", "@verify\ndef f(d: dict[int, int]) -> list[int]:\n    ensures(lambda r: r == sorted((v for k, v in d.items()), key=lambda v: 0))\n    return []", "equal keys"),
    ("error inside a comprehension", "@verify\ndef f(d: dict[str, int]) -> list[int]:\n    return [10 // v for v in d.values()]", "zero"),
    ("changing a set in its comprehension", "@verify\ndef f(s: set[int]) -> int:\n    ensures(lambda r: r == 0)\n    return len([x for x in s])", "postcondition"),
    ("property below verify", BOX + "    @verify\n    @property\n    def twice(self) -> int:\n        return 1", "write @property first"),
    ("join of a set", "@verify\ndef f(s: set[str]) -> str:\n    ensures(lambda r: r == ''.join(s))\n    return ''.join(s)", "any order"),
    ("setdefault alias", "@verify\ndef f(d: dict[str, list[int]]) -> None:\n    modifies(d)\n    x = d.setdefault('a', [])\n    x.append(1)", "alias"),
    ("setdefault keeps", "@verify\ndef f() -> None:\n    d = {'a': 1}\n    x = d.setdefault('a', 5)\n    assert x == 5", "assertion"),
    ("setdefault appends once", "@verify\ndef f(d: dict[str, list[int]], k: str) -> None:\n    modifies(d)\n    d.setdefault(k, []).append(1)\n    assert len(d[k]) == 1", "assertion"),
    ("update overwrites", "@verify\ndef f() -> None:\n    d = {1: 1}\n    d.update({1: 2})\n    assert d[1] == 1", "assertion"),
    ("update length", "@verify\ndef f(a: dict[int, int], b: dict[int, int]) -> None:\n    modifies(a)\n    a.update(b)\n    assert len(a) == len(old(a)) + len(b)", "assertion"),
    ("reverse moves", "@verify\ndef f(xs: list[int]) -> bool:\n    ensures(lambda r: r)\n    return xs[::-1] == xs", "postcondition"),
    ("reverse of mutable items", "@verify\ndef f(xs: list[list[int]]) -> list[list[int]]:\n    return xs[::-1]", "alias"),
    ("other step", "@verify\ndef f(xs: list[int]) -> list[int]:\n    return xs[::2]", "step"),
    ("step zero", "@verify\ndef f(k: int) -> None:\n    for i in range(0, 3, k):\n        pass", "must be positive"),
    ("split by nothing", "@verify\ndef f(s: str, t: str) -> list[str]:\n    return s.split(t)", "may be empty"),
    ("upper keeps the text", "@verify\ndef f(s: str) -> bool:\n    ensures(lambda r: r)\n    return s.upper() == s", "postcondition"),
    ("upper keeps the length", "@verify\ndef f(s: str) -> None:\n    assert len(s.upper()) == len(s)", "assertion"),
    ("split without separator can be empty", "@verify\ndef f(s: str) -> str:\n    return s.split()[0]", "index"),
    ("int of any text", "@verify\ndef f(s: str) -> int:\n    return int(s)", "may not be a whole number"),
    ("isdigit is not enough", "@verify\ndef f(s: str) -> int:\n    requires(s.isdigit())\n    return int(s)", "may not be a whole number"),
    ("forall over text, wrong", "@verify\ndef f(ws: list[str]) -> dict[str, int]:\n    ensures(lambda r: forall(lambda w: (w in r) == (w in ws)))\n    return {}", "postcondition"),
    ("isqrt of a negative", "import math\n@verify\ndef f(n: int) -> int:\n    return math.isqrt(n)", "precondition"),
    ("no contract", "import math\n@verify\ndef f() -> int:\n    return math.lcm(1, 2)", "no contract"),
    ("no contract, imported by name", "from math import floor\n@verify\ndef f() -> int:\n    return floor(1)", "no contract"),
    ("bisect of an unsorted list", "from bisect import bisect_left\n@verify\ndef f(xs: list[int]) -> int:\n    return bisect_left(xs, 1)", "precondition"),
    ("random is not repeatable", "import random\n@verify\ndef f() -> bool:\n    ensures(lambda r: r)\n    a = random.randint(1, 6)\n    b = random.randint(1, 6)\n    return a == b", "postcondition"),
    ("heappop of an unordered list", "from heapq import heappop\n@verify\ndef f(h: list[int]) -> int:\n    requires(len(h) > 0)\n    modifies(h)\n    return heappop(h)", "precondition"),
]  # fmt: skip


@pytest.mark.parametrize("name", GOOD)
def test_proved(name, tmp_path):
    ok, msgs = check(tmp_path, TOP + GOOD[name] + "\n")
    assert ok, msgs


@pytest.mark.parametrize("code,expect", [c[1:] for c in BAD], ids=[c[0] for c in BAD])
def test_refused(tmp_path, code, expect):
    ok, msgs = check(tmp_path, TOP + code + "\n")
    assert not ok, "accepted a wrong program!"
    assert any(e in m for m in msgs for e in expect.split("|")), msgs


@pytest.mark.parametrize("name", GOOD)
def test_correct_programs_also_run(name, tmp_path):
    """The decorators must leave behind code that Python accepts."""
    p = tmp_path / "run.py"
    p.write_text(HEADER + TOP + GOOD[name] + "\nif 'f' in globals() and f.__code__.co_argcount == 0:\n    f()\n")
    for cmd in ([str(p)], ["-m", "pyverus.cli", "erase", str(p), "-o", str(tmp_path / "plain.py")], [str(tmp_path / "plain.py")]):
        r = subprocess.run([sys.executable, *cmd], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
