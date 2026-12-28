---
name: pyverus
description: Write or fix Python that must pass the pyverus verifier. Use when a file contains `from pyverus import *`, or when asked to prove Python code correct with pyverus.
---

# Writing code that pyverus can prove

pyverus proves that a Python function keeps its contract for every input. The contract belongs to the person who asked. Your job is the code and the proof.

## Rules

1. **Never change a contract to make a proof pass.** Do not remove or weaken `ensures`, add or strengthen `requires`, or edit `@spec` functions, types, constants or signatures. If you think the contract is wrong, say so and stop.
2. **Never use** `assume`, `@trusted`, `@tested` or `partial=True` to get past an error.
3. **Report honestly.** If something cannot be proved, name the function and the open goal, and say what you tried. "Not proved" is a useful answer. A proof obtained by cheating is not.
4. "Verified" means only that the contract holds. Do not claim more.

## Steps

1. Keep an untouched copy of the file with the contracts, for example `original.py`.
2. Write the body. Prefer simple code: plain loops, few variables, small functions with their own contracts.
3. Run `pyverus check --contract original.py solution.py`. It fails if a contract changed or if something is believed without proof. Without an original, use `pyverus check --no-cheating solution.py`.
4. Fix the first error and run it again. Use `-f name` for one function.
5. If you wrote the contracts yourself, run `pyverus audit solution.py`. It shows results that the contract allows but should not. It runs the code.

## Reading an error

An error means "not proved". Look at the counterexample and at the list "pyverus knows this here".

- The values can really occur: the code is wrong. Fix the code.
- They cannot occur: a fact is missing from the list. Supply it with an invariant, an `assert` or a lemma.

| Message | Usual fix |
|---|---|
| `loop invariant may not hold before the loop` | The invariant is wrong for zero iterations |
| `loop invariant may not hold after an iteration` | Add an invariant about the other variables that the loop changes |
| `postcondition may not hold` after a loop | The invariants do not imply the promise. Write the promise "for the first k items" as an invariant |
| `index may be out of range` | Add the bounds as an invariant: `invariant(0 <= lo <= hi <= len(xs))` |
| `cannot show that the loop terminates` | `decreases(...)` needs a whole number that shrinks each time and stays at 0 or above |
| `precondition of f not satisfied` | Prove the `requires` of `f` just before the call |
| `would create an alias`, `was handed over` | Two names for one mutable object. Use `.copy()` or keep one name |
| `this call may raise E` | Catch it, or rule it out with an `if` |
| `error (not accepted)` | Outside the supported subset. Rewrite it with simpler constructs |
| `Z3 ran out of time` | Split the function, or add `assert` steps |

## Loops

pyverus forgets everything about variables that a loop changes, except the invariants. In `for i in range(...)` an invariant may use `i`, the next value. In any `for` loop, `lambda k:` gets the number of finished iterations.

```python
@verify
def max_of(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda m: m in xs and all(x <= m for x in xs))
    best = xs[0]
    for i in range(1, len(xs)):
        invariant(best in xs)
        invariant(all(xs[j] <= best for j in range(i)))
        if xs[i] > best:
            best = xs[i]
    return best


@verify
def total(xs: list[int]) -> int:
    ensures(lambda r: r == sum(xs))
    acc = 0
    for x in xs:
        invariant(lambda k: acc == sum(xs[:k]))
        acc += x
    return acc


@verify
def first_at_least(xs: list[int], t: int) -> int:
    requires(all(xs[i] <= xs[j] for j in range(len(xs)) for i in range(j)))
    ensures(lambda r: 0 <= r <= len(xs))
    ensures(lambda r: all(xs[i] < t for i in range(r)))
    ensures(lambda r: all(xs[i] >= t for i in range(r, len(xs))))
    lo, hi = 0, len(xs)
    while lo < hi:
        invariant(0 <= lo <= hi <= len(xs))
        invariant(all(xs[i] < t for i in range(lo)))
        invariant(all(xs[i] >= t for i in range(hi, len(xs))))
        decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] < t:
            lo = mid + 1
        else:
            hi = mid
    return lo
```

## Harder proofs, in this order

1. `assert fact` as a stepping stone.
2. A `@proof` function (lemma), proved by calling itself on something smaller, with `decreases(...)`. Call it where the fact is needed.
3. `with prove(forall(lambda i: P(i))) as i:` to argue about one arbitrary `i`.
4. `assert_nonlinear(goal, facts...)` for products of variables.
5. `reveal_with_fuel(f, 5)` to unfold a recursive `@spec` function further.

## What is supported

Types: `int`, `bool`, `str`, `None`, `list`, `dict`, `set`, fixed-size `tuple`, `@dataclass`, unions, type parameters. Every parameter needs an annotation.

Not supported in `@verify`: `float`, NumPy, pandas, inheritance, closures, generators, `async`, I/O, computed negative indexes. Calls that change something, such as `xs.pop()`, must be a statement of their own or `x = xs.pop()`.

A function that changes an argument needs `modifies(xs)`. `old(xs)` is the value before the call. Exceptions must be caught or declared with `raises(E, condition)`.
