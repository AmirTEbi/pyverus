# pyverus

A static verifier for a subset of Python, modelled on [Verus](https://github.com/verus-lang/verus) (which does this for Rust).

You write down what a function should do. pyverus then proves that it does so for **every** possible input, or shows you where the proof fails. Nothing is executed, and no test inputs are needed.

```python
from pyverus import *

@verify
def max_of(xs: list[int]) -> int:
    requires(len(xs) > 0)                      # what callers must guarantee
    ensures(lambda m: m in xs)                 # what the function promises
    ensures(lambda m: all(x <= m for x in xs))
    best = xs[0]
    for i in range(1, len(xs)):
        invariant(best in xs)                  # what stays true in the loop
        invariant(all(xs[j] <= best for j in range(i)))
        if xs[i] > best:
            best = xs[i]
    return best
```

A verified file is still ordinary Python. The annotations are removed when it is imported, so they cost nothing at run time.

## Use

```bash
source env.sh                                  # once per shell
pyverus check examples/01_basics.py            # verify a file
pyverus check -v -j 4 examples/*.py            # several files, listing every function
pyverus check -f max_of examples/01_basics.py  # one function
pyverus erase examples/01_basics.py            # print it without annotations
```

`--json` gives machine-readable output, `-t` sets the time limit per proof step and `--log-smt DIR` saves the queries sent to Z3. The exit code is 0 only if everything was proved.

Fresh install: `source env.sh && uv python install 3.12 && uv sync --managed-python`, then `source env.sh` again.

## Read next

- [docs/GUIDE.md](docs/GUIDE.md): a tutorial that assumes no background in verification.
- [examples/](examples): five verified files, from easy to hard.
- [docs/DESIGN.md](docs/DESIGN.md): how it works, how it compares to Verus, and what you have to trust.

## What is supported

| | |
|---|---|
| Types | `int`, `bool`, `str`, `None`, `list`, `dict`, `set`, fixed-size `tuple`, `@dataclass` (frozen or not), unions such as `A \| B \| None`, type parameters `[T]` |
| Code | `if`, `while`, `for` (also `enumerate`, `zip`, `reversed`, `.items()`), `match`, `break`/`continue`/`else`, recursion, methods, simple comprehensions, `raise` |
| Proofs | pre- and postconditions, loop invariants, termination, `@spec` functions, `@proof` lemmas, quantifiers, `old(...)`, `choose`, nonlinear arithmetic |

**Not supported:** `float`, NumPy/pandas, `try`/`except`, inheritance, closures, generators, `async`, I/O, threads. pyverus rejects these with a message instead of guessing. Code that needs them can be wrapped in a `@trusted` function, whose contract is believed without proof.

## Tests

```bash
pytest -q -n 4
```
