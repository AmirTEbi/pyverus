# Changelog

Versions follow [semantic versioning](https://semver.org). Before 1.0, a new minor version may change what is accepted. A fix for accepting a *wrong* program is always listed under **Soundness**.

## 0.8.0 - 2026-12-29

### Soundness
- A loop variable that holds a whole pair, as in `for p in enumerate(xs)`, `zip(...)` or `d.items()`, was not recognised as sharing its mutable parts with the collection. A change such as `q = p; q[1].append(1)` went unnoticed, so a false statement about the collection could be proved. This affects all earlier versions. Such changes are now refused. A new test compares over 400 programs of this kind with Python.

### Added
- Ordinary classes with a verified `__init__`, `@property`, `@staticmethod`, `__len__` and `__contains__`.
- `@rule`: a fact that always holds for the objects of a class. It is proved whenever an object is created, changed, returned or passed on, and can be used everywhere else.
- `collections.deque` and `collections.Counter`.
- Contracts for parts of `math`, `bisect`, `heapq` and `random`. They are believed, not proved, and the ones you use are listed.
- `Sequence`, `Iterable`, `Collection` and `Mapping` as names for `list` and `dict`.
- `if xs:` and `not xs` for lists, strings, dicts and sets, also inside `and` and `or`.
- `setdefault` and `update`, `in d.values()` and `in d.items()`, `list(d)`, list comprehensions over sets and dicts, `xs[::-1]`, `range` with a computed step.
- String methods such as `upper`, `strip`, `split`, `join`, `replace` and `find`, and `int(s)`. Little can be proved about their results.
- `pyverus check -f withdraw` also finds `Account.withdraw`.
- `examples/09_classes.py`.

### Changed
- `pyverus audit` also tries to change each field of an object that the function may modify. So it finds contracts that forget to say what stays the same.
- Counterexamples use short lists and small numbers where possible.
- `forall` and `exists` work out the type of their variable from how it is used.
- An error in a class is reported once, with the reason, and no longer as an internal error.
- pyverus now refuses `==` between objects of ordinary classes, and between Counters.

## 0.7.1 - 2026-12-29

### Soundness
- `@verify` on a method of an unsupported class (for example one that is not a `@dataclass`), on a nested or `async` function, inside an `if`, or written as `@pyverus.verify`, was skipped without a message and the run could end with "0 errors". These are now errors. `--no-cheating` already refused ordinary classes.

## 0.7.0 - 2026-12-29

### Added
- `pyverus audit`: finds contracts that say too little. It first tries to prove that the contract allows only one outcome. If that fails, it changes the code and shows a change that still verifies but gives a different result.
- `pyverus check --no-cheating`: also fails on `assume`, `@trusted`, `@tested`, `partial=True`, functions without `@verify`, contradictory requirements, imports that were not checked, and unverified code that runs at import.
- `pyverus check --contract ORIGINAL`: also fails if the contracts, `@spec` functions, types or constants differ from those in the original file. Meant for code written by an LLM.
- `pyverus skill`: prints instructions for an LLM that has to write code pyverus can prove.
- Errors now list what pyverus knows at that point, with line numbers.
- A note for functions marked `@verify(partial=True)`.

### Fixed
- With `-v`, a function with an unsupported type in its signature was listed as "ok", although the run as a whole failed.

## 0.6.0 - 2026-12-29

### Added
- `@tested` and `pyverus test`: contracts for ordinary Python, including NumPy and pandas. The function is run on many generated inputs and the simplest one that breaks the contract is shown. This is evidence, not a proof, and is always reported separately from verified functions.
- `pyverus.inputs`: `array`, `columns` and `between` describe inputs inside type annotations. Array sizes with the same name have to agree, also in the result.
- Verified code can call `@tested` functions whose parameters and result have supported types.
- `examples/08_numpy_pandas.py`.

### Changed
- pyverus now depends on `hypothesis`, which generates the inputs.

## 0.5.0 - 2026-12-28

### Added
- `sorted` for dicts and sets: `sorted(d)`, `sorted(d.items())`, `sorted(d.values())` and `sorted(s)`, also with `key=` and `reverse=`. If items can have equal keys, their order is treated as unknown.
- `min` and `max` with `key=` and `default=`. With equal keys they return the first item, as in Python.
- `min` and `max` of strings, tuples, dicts, sets, `d.items()` and `d.values()`.
- `sorted`, `min` and `max` over `range`, `enumerate`, `zip`, `reversed` and generator expressions, for example `min(range(len(xs)), key=lambda i: xs[i])`.

## 0.4.0 - 2026-12-28

### Added
- `sorted(xs, key=..., reverse=...)` and `xs.sort(key=..., reverse=...)`, for lists of any type. Keys can be `int`, `bool`, `str` or tuples of these. Items with equal keys keep their original order, as in Python.
- `sorted` and `sort` without a key for lists of `bool`, `str` and tuples, not only `int`.
- `<`, `<=`, `>` and `>=` for strings and tuples.
- `examples/07_sorting.py`.

### Changed
- Results of sorting short, known lists, such as `sorted([3, 1, 2]) == [1, 2, 3]`, are now usually proved.

### Fixed
- A possible crash of the whole program, caused by the `z3` package releasing memory too early. No released version is known to be affected.

## 0.3.0 - 2026-12-28

### Added
- `try` / `except` / `else` / `finally`, with several handlers, tuples of exceptions, `as e`, re-raising and `raise ... from e`. Exceptions from indexing, missing keys, division by zero, `pop`, `remove`, `index`, `min` and `max` can be caught, as can those of functions that declare `raises(...)`.
- Your own exception classes, if their body is only `pass` or a docstring.
- `raises(KeyError, k not in d)` now also covers exceptions from built-in operations, not only `raise` statements, and lets exceptions of called functions pass through.
- `str(x)`; nothing is known about the result unless `x` is a string.

### Changed
- `raises(E, ...)` also permits subclasses of `E`, as `except E` does in Python.

## 0.2.0 - 2026-12-28

### Added
- Slices behave as in Python when they run past the end: `xs[:3]` works on a shorter list.
- List comprehensions with `if`.
- `T | None` in generic functions.
- `PYVERUS_CHECK=1` checks, at run time, argument types and `requires` when functions are called, and the promises of `@trusted` functions.
- `pyverus check --watch`, `pyverus check --short`, `pyverus --version`, `python -m pyverus`.
- VS Code tasks that show errors in the editor.
- MIT licence, automatic tests and releases on GitHub.

### Changed
- A computed slice bound must be shown to be non-negative; the other slice bound requirements are gone.
- A type parameter can no longer stand for a type that includes `None`.

## 0.1.0 - 2026-12-28

First version: contracts, loop invariants, termination, `@spec` and `@proof` functions, ownership checking, dataclasses, unions, `match`, lists, dicts, sets and strings.
