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

**For NumPy, pandas and other libraries**, where proofs are out of reach, the same contracts can be tested on many generated inputs with `@tested` and `pyverus test`. See [Two levels](#two-levels).

A verified file is still ordinary Python. The annotations are removed when it is imported, so they cost nothing at run time.

## Use

```bash
source env.sh                                  # once per shell
pyverus check examples/01_basics.py            # verify a file
pyverus check -v -j 4 examples/*.py            # several files, listing every function
pyverus check -f max_of examples/01_basics.py  # one function
pyverus erase examples/01_basics.py            # print it without annotations
```

`--watch` checks again each time you save. `--short` prints one line per problem, for editors. `--json` gives machine-readable output, `-t` sets the time limit per proof step and `--log-smt DIR` saves the queries sent to Z3. The exit code is 0 only if everything was proved.

Fresh install: `source env.sh && uv python install 3.12 && uv sync --managed-python`, then `source env.sh` again.

**In VS Code or code-server:** open this folder and choose *Terminal > Run Task > pyverus: watch this file*. Problems are underlined as you save.

**Calling verified code from ordinary code:** run with `PYVERUS_CHECK=1` to check the arguments at run time, for example `PYVERUS_CHECK=1 python my_script.py`.

## Two levels

| | `@verify`, `pyverus check` | `@tested`, `pyverus test` |
|---|---|---|
| Works for | the subset of Python listed below | any Python function, including NumPy and pandas |
| What it does | proves the contract | runs the function on 200 generated inputs |
| A pass means | true for **every** input | no mistake found in the inputs that were tried |
| Runs your code | no | **yes**: do not use it on code that deletes files or sends data |

## Code from an LLM

```bash
pyverus check --contract original.py solution.py  # fails if a contract was changed or a proof was faked
pyverus audit solution.py                         # finds contracts that say too little (runs the code)
pyverus skill                                     # instructions to give to the LLM
```

You write the contracts, the LLM writes the code and the proof. See [section 15 of the guide](docs/GUIDE.md#15-code-written-by-an-llm).

## Read next

- [docs/GUIDE.md](docs/GUIDE.md): a tutorial that assumes no background in verification.
- [examples/](examples): nine files, from easy to hard.
- [docs/DESIGN.md](docs/DESIGN.md): how it works, how it compares to Verus, and what you have to trust.

## What is supported

| | |
|---|---|
| Types | `int`, `bool`, `str`, `None`, `list`, `dict`, `set`, fixed-size `tuple`, `@dataclass`, ordinary classes with `__init__`, `deque`, `Counter`, unions such as `A \| B \| None`, type parameters `[T]`. `Sequence`, `Iterable`, `Mapping` mean `list`, `list`, `dict` |
| Code | `if`, `while`, `for` (also `enumerate`, `zip`, `reversed`, `.items()`), `match`, `break`/`continue`/`else`, recursion, methods, `@property`, `@staticmethod`, list comprehensions with one `for`, `raise`, `try`/`except`/`else`/`finally`, `sorted`/`min`/`max` with `key=` |
| Standard library | parts of `math`, `bisect`, `heapq` and `random`, through contracts that are believed and tested, not proved |
| Proofs | pre- and postconditions, `@rule` for facts that always hold for a class, loop invariants, termination, `@spec` functions, `@proof` lemmas, quantifiers, `old(...)`, `choose`, nonlinear arithmetic |

**Not supported by `@verify`:** `float`, NumPy/pandas, inheritance, generic classes, `Enum`, closures, generators, `async`, I/O, threads. pyverus rejects these with a message instead of guessing. Code that needs them can be put in a `@tested` function, whose contract is tested, or in a `@trusted` one, whose contract is simply believed.

## Development

`pytest -q -n 4` runs the tests. See [CONTRIBUTING.md](CONTRIBUTING.md) for the rules and how to make a release, and [CHANGELOG.md](CHANGELOG.md) for what changed.

## Licence

[MIT](LICENSE)
