"""Dicts, sets, strings and generic functions."""
from pyverus import *


@verify
def index_of_each(words: list[str]) -> dict[str, int]:
    ensures(lambda d: all(w in d for w in words))
    ensures(lambda d: forall(lambda w: implies(w in d, 0 <= d[w] < len(words) and words[d[w]] == w), w=str))
    seen: dict[str, int] = {}
    for i, w in enumerate(words):
        invariant(lambda k: all(words[j] in seen for j in range(k)))
        invariant(lambda k: forall(lambda w: implies(w in seen, 0 <= seen[w] < k and words[seen[w]] == w), w=str))
        if w not in seen:
            seen[w] = i
    return seen


@verify
def has_duplicate(xs: list[int]) -> bool:
    ensures(lambda r: r == exists(lambda i, j: 0 <= i < j < len(xs) and xs[i] == xs[j]))
    seen: set[int] = set()
    for i in range(len(xs)):
        invariant(seen == set(xs[:i]))
        invariant(forall(lambda a, b: implies(0 <= a < b < i, xs[a] != xs[b])))
        if xs[i] in seen:
            return True
        seen.add(xs[i])
    return False


@verify
def is_palindrome(s: str) -> bool:
    ensures(lambda r: r == all(s[i] == s[len(s) - 1 - i] for i in range(len(s))))
    lo, hi = 0, len(s) - 1
    while lo < hi:
        invariant(0 <= lo and hi == len(s) - 1 - lo and lo <= hi + 1)
        invariant(all(s[i] == s[len(s) - 1 - i] for i in range(lo)))
        decreases(hi - lo)
        if s[lo] != s[hi]:
            return False
        lo += 1
        hi -= 1
    return True


@verify
def reverse[T](xs: list[T]) -> list[T]:
    ensures(lambda r: len(r) == len(xs) and all(r[i] == xs[len(xs) - 1 - i] for i in range(len(xs))))
    out: list[T] = []
    for i in range(len(xs)):
        invariant(len(out) == i)
        invariant(all(out[j] == xs[len(xs) - 1 - j] for j in range(i)))
        out.append(xs[len(xs) - 1 - i])
    return out


@verify
def reverse_ints(xs: list[int]) -> list[int]:
    requires(len(xs) == 2)
    ensures(lambda r: r == [xs[1], xs[0]])
    return reverse(xs)


@verify
def positive_only(d: dict[str, int]) -> bool:
    ensures(lambda r: r == forall(lambda k: implies(k in d, d[k] > 0), k=str))
    for k, v in d.items():
        invariant(lambda done: forall(lambda k: implies(k in done, d[k] > 0), k=str))
        if v <= 0:
            return False
    return True


if __name__ == "__main__":
    print(index_of_each(["a", "b", "a"]), has_duplicate([1, 2, 1]), is_palindrome("level"), reverse("x y z".split()))
