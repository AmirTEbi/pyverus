# A guide to pyverus

No background in verification is needed. You need to be comfortable reading Python.

## 1. The idea

A test checks one input. A verifier checks all of them at once, by treating the function as a piece of mathematics.

It needs two things from you:

1. **A contract**: what the function requires and what it promises.
2. **Hints** in places where a machine cannot see why the promise holds. Loops are the main case.

pyverus turns the function into many small logical questions, such as "given what is known here, is `i < len(xs)` always true?". It sends them to [Z3](https://github.com/Z3Prover/z3), a program that answers such questions. If every answer is yes, the function is verified.

## 2. Contracts

```python
@verify
def average(a: int, b: int) -> int:
    requires(a <= b)
    ensures(lambda m: a <= m <= b)
    return a + (b - a) // 2
```

- `requires(...)` is an assumption. pyverus checks it at every call from verified code.
- `ensures(lambda result: ...)` is a promise about the return value.

Even without a contract, pyverus proves that a `@verify` function never crashes with an index error, a missing key, a division by zero or an unexpected `None`, and that it always finishes.

**A proof is only as good as its contract.** A sorting function that promises only "the result is sorted" can return `[]` and be verified. You also need "the result contains the same items": `permutation(result, xs)`. [Section 13](#13-is-the-contract-strong-enough) shows how to find such gaps.

**Callers see only the contract**, never the body. If a caller needs a fact about the result, the contract has to state it.

## 3. When it fails

[examples/broken.py.txt](../examples/broken.py.txt) is a binary search with a classic mistake. pyverus reports:

```
error: index may be out of range (pyverus requires 0 <= index < len)
  --> find.py:14:12
   |
14 |         if xs[mid] == target:
   |            ^^^^^^^
  possible counterexample (Z3's best guess, may be spurious):
    xs = [0]
    target = 0
    lo = 1
    hi = 1
    mid = 1
```

With one element, the search can reach `lo == hi == 1` and read past the end. The loop should say `lo < hi`.

**An error does not always mean a bug.** It means "I could not prove this". There are three possible causes:

| Cause | What to do |
|---|---|
| The code is wrong | Fix the code |
| The contract is wrong or too weak | Fix the contract, often a missing `requires` |
| Both are right, but the proof needs a hint | Add an invariant, an `assert` or a lemma |

Below the counterexample, pyverus lists what it knows at that point, such as `requires` clauses, invariants and conditions. If the fact you need is not in the list, that is what is missing.

The counterexample helps you decide. If those values can really occur, it is a bug. If they cannot, pyverus is missing a fact that you know: write it down as an invariant.

## 4. Loops

pyverus does not know how often a loop runs, so it forgets everything about the variables the loop changes, except what you state as an **invariant**: something true before the loop and after every iteration.

```python
@verify
def total(xs: list[int]) -> int:
    ensures(lambda r: r == sum(xs))
    acc = 0
    for x in xs:
        invariant(lambda k: acc == sum(xs[:k]))
        acc += x
    return acc
```

How to find one: ask "what is true halfway through?". Here, after `k` items, `acc` is the sum of the first `k`. When the loop ends `k` is `len(xs)`, which gives the promise.

- In `for i in range(...)`, you can use `i` directly. It means the next value to be processed.
- In any `for` loop, `lambda k:` receives the number of finished iterations. For dicts and sets it receives the set of keys already seen.
- A `while` loop also needs `decreases(...)`: a number that gets smaller each time and is never negative, which shows that the loop ends. A common choice is `decreases(hi - lo)`.

## 5. Changing things

A function that changes an argument must say so. `old(...)` is the value from before the call.

```python
@verify
def push(xs: list[int], x: int) -> None:
    modifies(xs)
    ensures(xs == old(xs) + [x])
    xs.append(x)
```

In Python, two names can refer to the same list, and changing one silently changes the other. pyverus prevents this with one rule: **a mutable object has one owner.**

```python
a = [1]
b = a          # b takes over the list; using `a` after this is an error
b = a.copy()   # fine: now there are two lists
```

If a message says something "would create an alias" or "was handed over", make a copy, or keep using one name.

## 6. Specification functions and lemmas

When a contract needs a concept that Python lacks, define it with `@spec`. These functions are mathematics and never run.

```python
@spec
def fib(n: int) -> int:
    decreases(n)
    return n if n <= 1 else fib(n - 1) + fib(n - 2)
```

If Z3 cannot see a fact by itself, prove it separately with `@proof`. The body is the argument. Calling the lemma on something smaller is a proof by induction.

```python
@proof
def triangle_formula(n: int) -> None:
    requires(n >= 0)
    ensures(2 * triangle(n) == n * (n + 1))
    decreases(n)
    if n > 0:
        triangle_formula(n - 1)                                 # true for n-1 ...
        assert_nonlinear(n * (n + 1) == (n - 1) * n + 2 * n)    # ... so true for n
```

Then call `triangle_formula(n)` wherever you need the fact.

## 7. Tools for difficult proofs

Try them in this order.

1. `assert something` adds a stepping stone. Move it around to find the exact point where pyverus loses track.
2. `with prove(P):` contains the reasoning for `P`. `with prove(forall(lambda i: ...)) as i:` lets you argue about one arbitrary `i`.
3. `assert_nonlinear(goal, *facts)` is for multiplying variables, which Z3 finds hard. It uses only the facts you list.
4. `reveal_with_fuel(f, 5)` unfolds a recursive `@spec` function up to 5 levels. The default is 2.
5. `choose(lambda k: P(k))` gives you a value for which `P` holds, if one exists.
6. `assume(P)` believes `P` without proof. Use it to test whether `P` is the missing piece, then remove it. pyverus lists every remaining `assume`.

## 8. Differences from ordinary Python

- `xs[i]` needs `0 <= i < len(xs)`. A negative position is allowed only as a literal, such as `xs[-1]`.
- Slices past the end are shortened, as in Python. A computed bound, as in `xs[:n]`, must not be negative. Inside contracts a negative computed bound counts as 0.
- A loop variable cannot be used after its loop.
- `if xs:` works for lists, strings, dicts and sets, but `xs or ys` as a value does not. Use `xs if xs else ys`.
- `Sequence[int]` and `Iterable[int]` mean `list[int]`, and `Mapping` means `dict`. A tuple or a generator is not accepted there.
- Methods such as `s.upper()`, `s.split(",")` and `s.replace(a, b)` can be used in code and in contracts, but pyverus hardly knows what they do. It knows that the same input gives the same result, so `ensures(lambda r: r == s.strip().lower())` can be proved, and `s.upper().isupper()` cannot.
- The order of a set or dict is treated as unknown, also in `list(d)` and `[k for k in d]`. Use `sorted(...)` if the order matters.
- Calls that change something (`xs.pop()`) must be a statement of their own or `x = xs.pop()`.
- Inside contracts nothing is checked for crashes: an out-of-range `xs[i]` there is just an unknown value. Write the bounds in, as in `implies(0 <= i < len(xs), ...)`.

## 9. Exceptions

A `@verify` function may not raise anything by surprise. For each possible exception you have three choices.

**Rule it out**, with a `requires` or a check. **Catch it:**

```python
try:
    return table[key]
except KeyError:
    return default
```

**Or declare it**, so that callers have to deal with it:

```python
@verify
def withdraw(balance: int, amount: int) -> int:
    raises(NotEnoughMoney, amount > balance)
    ensures(lambda r: r == balance - amount and r >= 0)
```

`raises(E, condition)` means that `E` is raised *only if* the condition holds. It does not promise that `E` is *always* raised then. If callers need to know that a normal return means "there was enough money", say so in `ensures`, as `r >= 0` does here.

In a handler, remember that part of the `try` block has already run. If something was changed before the exception, it stays changed. See [examples/06_exceptions.py](../examples/06_exceptions.py).

## 10. Sorting

`sorted` and `.sort` work as in Python, with `key=` and `reverse=`:

```python
@verify
def by_age(people: list[Person]) -> list[Person]:
    ensures(lambda r: r == sorted(people, key=lambda p: p.age))
    return sorted(people, key=lambda p: p.age)
```

After sorting, pyverus knows that the list has the same items, that the keys are in order, and that items with equal keys kept their original order.

- A key is an `int`, `bool`, `str` or a tuple of these. A tuple sorts by its first part, then the second: `key=lambda p: (-p.age, p.name)`.
- Write the key as a `lambda`, or use a built-in such as `len` or `abs`. It cannot call your own `@verify` functions.
- The key must work for every item. `key=lambda n: score[n]` needs every `n` to be in `score`, or a `try` or `raises` for the `KeyError`.
- `sorted(xs)` is refused if the items are mutable, because the new list would share them. Use `xs.sort()` instead.

**`min` and `max`** take `key=` and `default=` too. `max(d, key=lambda k: d[k])` is the key with the largest value, and `min(range(len(xs)), key=lambda i: xs[i])` is the position of the smallest item. Without `default=`, show that the collection is not empty.

**Dicts and sets** can be sorted as well: `sorted(d.items(), key=lambda kv: kv[1])`. There is one catch. Two equal dicts can list their items in different orders, so when two items have equal keys, nobody can say which comes first. pyverus then knows only that the items are the right ones and that the keys are in order. A contract that says `r == sorted(d.items(), key=lambda kv: kv[1])` is refused. Either describe the result:

```python
ensures(lambda r: all(r[i][1] <= r[j][1] for j in range(len(r)) for i in range(j)))
```

or break ties with the dict key, which is unique: `key=lambda kv: (kv[1], kv[0])`.

See [examples/07_sorting.py](../examples/07_sorting.py).

## 11. Classes

A `@dataclass` works as it is. An ordinary class needs a verified `__init__`:

```python
class Account:
    @verify
    def __init__(self, owner: str) -> None:
        ensures(self.owner == owner and self._balance == 0)
        self.owner = owner
        self._balance = 0
        self._history: list[int] = []

    @rule
    def never_negative(self) -> bool:
        return self._balance >= 0
```

- Set every field directly in `__init__`, not inside an `if` or a loop. pyverus reads the type from the value or the parameter. If it cannot, write it: `self._history: list[int] = []`.
- **`@rule`** states something that is true of every object of this class, always. You do not repeat it in `requires` and `ensures`. pyverus assumes it for every object it receives, and proves it again when an object is created, passed to a function, returned, or left behind by an exception. In between, a method may break it for a moment.
- Callers see only the contracts, so a method that changes `self` should also say what stays the same, for example `self.owner == old(self.owner)`.
- After a caught exception, nothing is known about an object that the function was allowed to change, except its rules.
- `@property` and `@staticmethod` go above `@verify`. `__len__` and `__contains__` work with `len(x)` and `k in x`.
- `==` between objects of an ordinary class is refused, because Python then asks whether they are the *same* object. Compare their fields.

Not supported: inheritance, generic classes, `Enum`, other special methods such as `__eq__`, and class variables. Rules are not checked by `PYVERUS_CHECK=1`, and code outside pyverus can break them by setting a field. See [examples/09_classes.py](../examples/09_classes.py).

### The standard library

`deque` and `Counter` are built in. For these functions pyverus comes with contracts:

| Module | Functions |
|---|---|
| `math` | `isqrt`, `gcd`, `factorial`, `comb` |
| `bisect` | `bisect`, `bisect_left`, `bisect_right`, `insort` (lists of `int`) |
| `heapq` | `heappush`, `heappop`, `heapify` (lists of `int`) |
| `random` | `randint`, `randrange`, `choice`, `shuffle`, `sample`, `seed` |

These contracts are believed, not proved, and `pyverus check` lists the ones you use. The tests of pyverus try each of them on many inputs. They are ordinary files in [src/pyverus/contracts](../src/pyverus/contracts), where you can read exactly what is promised. For any other library function, write such a wrapper yourself with `@trusted` or `@tested`.

## 12. Using verified functions from ordinary code

pyverus checks calls between verified functions. It cannot see calls from other code, such as a notebook or a script. There, a proof only helps if the caller respects `requires` and the types.

Set `PYVERUS_CHECK=1` to check this while the program runs:

```
$ PYVERUS_CHECK=1 python my_script.py
pyverus.runtime.ContractError: max_of: the caller broke `requires(len(xs) > 0)`
```

It also checks that `@trusted` functions keep their promises. Clauses that only the verifier understands, such as `forall` and `@spec` functions, are skipped. It is off by default because it takes time.

## 13. NumPy, pandas and other libraries

pyverus cannot *prove* anything about NumPy or pandas. Most of their code is not Python, and calculations with `float` are rounded. What it can do is *test* your contract on many inputs. Write `@tested` instead of `@verify`:

```python
from typing import Annotated
import numpy as np
from pyverus import *
from pyverus.inputs import array

@tested
def standardize(x: Annotated[np.ndarray, array("n", "m")]) -> Annotated[np.ndarray, array("n", "m")]:
    requires(len(x) > 0)
    ensures(lambda r: np.isfinite(r).all())
    return (x - x.mean(axis=0)) / x.std(axis=0)
```

`pyverus test file.py` then shows the simplest input that breaks the promise:

```
error: standardize: this promise is broken: the result is array([[nan]], dtype=float64)
  with this input:
    x = array([[0.0]], dtype=float64)
```

A column in which all values are equal has a standard deviation of 0.

**Describe the inputs** in the type annotation:

| Annotation | Meaning |
|---|---|
| `Annotated[np.ndarray, array("n", "m")]` | a matrix; everything called `"n"` has the same size. Options: `dtype=`, `low=`, `high=`, `nan=True` |
| `Annotated[pd.DataFrame, columns({"age": int, "city": str})]` | a table with these columns. Option: `missing=True` |
| `Annotated[float, between(0, 1)]` | a number in this range |
| `Annotated[T, s]` | anything a [Hypothesis](https://hypothesis.readthedocs.io) strategy `s` can generate |

Ordinary types (`int`, `float`, `str`, `list[int]`, dataclasses and so on) need no description.

**Always checked**, even without a contract: the function does not crash, returns the annotated type and shape, and does not change an argument unless `modifies(...)` says so.

**Good to know**
- Passing is not a proof. A mistake that needs an unusual input can be missed. `-n 5000` tries more inputs.
- Inputs are small: sizes up to 5 or 6, whole numbers from -1000 to 1000, and floats up to a million. NaN and missing values appear only if you ask for them.
- Compare floats with `np.isclose` or `np.allclose`, not with `==`.
- `forall` cannot be run; use `all(... for i in range(...))`.
- **The code really runs**, including everything at the top level of the file. Do not test functions that delete files, send data or cost money. Run code you do not trust, such as unread code from an LLM, in a container.
- Only functions at the top level of a file can be tested, not methods.

**Combining both.** Verified code may call a `@tested` function with simple types, such as `list[int]`, and then relies on its contract. The output says so. Put as much logic as you can in `@verify` functions, and keep the NumPy part small.

## 14. Is the contract strong enough?

`average` in section 2 is verified. But its contract only says that the result lies between `a` and `b`. `pyverus audit file.py` finds this:

```
weak contract: average: the contract does not say which of these results is right
  this change also keeps the contract: the whole body is `return a`  (line 17)
    a = 0, b = 2
    now:    returns 0
    before: returns 1
```

A function that simply returns `a` would be verified too. If that is not acceptable, add a clause such as `ensures(lambda m: m == (a + b) // 2)`.

| Verdict | Meaning |
|---|---|
| `exact` | Proved: for every input, the contract allows only one outcome |
| `no gap` | Not proved, but none of the changes that were tried got through |
| `unclear` | A change got through, but could not be run to see whether it matters |
| `weak` | A change got through and gives a different result |

- **`weak` is a question, not an error.** Sometimes several results are fine, for example any position of a repeated item.
- **`exact` does not mean right.** A contract can say exactly the wrong thing. Only you can judge that.
- For a function with `raises(E, condition)`, a common finding is that raising is optional. Say in `ensures` what must be true when the function returns.
- `audit` runs your functions and changed versions of them, including any `@trusted` functions they call. The warning in section 13 applies.

## 15. Code written by an LLM

An LLM can write the code and the proof. You own the contract, because it is the only part that says what you want.

1. **Write the contracts** in a file, with `raise NotImplementedError` as the body of each function. Call it `original.py`.
2. **Check that they are strong enough** once there is a first solution, with `pyverus audit solution.py`.
3. **Give the LLM the instructions.** For Claude Code:
   ```bash
   mkdir -p .claude/skills/pyverus && pyverus skill > .claude/skills/pyverus/SKILL.md
   ```
   For another LLM, paste the output of `pyverus skill` into the prompt.
4. **Check the result:**
   ```bash
   pyverus check --contract original.py solution.py
   ```

An LLM that gets stuck may be tempted to change the question instead of the answer. `--contract` refuses that. It fails if a contract, `@spec` function, type or constant differs from the original, and if the solution contains something that is believed instead of proved: `assume`, a new `@trusted` or `@tested` function, `partial=True`, a function without `@verify`, or code that runs at import. New functions and lemmas are fine.

Without an original file, `pyverus check --no-cheating solution.py` does the second half. You then have to read the contracts yourself.

`check` never runs the code. `test` and `audit` do, so use those only in a container if you have not read the code. Code under `if __name__ == "__main__":` is not checked by any of them.

## 16. Where to start

Work through `examples/` in order. For practice, delete an invariant from `02_search_and_sort.py` and see what the error says, then try to write it back yourself.
