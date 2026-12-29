# Design

## Pipeline

```
source ──► frontend.py ──► vcgen.py ──────────► solve.py ──► report (cli.py)
           names, types,    symbolic execution,   Z3 on each
           contracts        ownership rules       obligation
                                 │
                              smt.py: how Python values look in logic
```

| File (`src/pyverus/`) | Role | Counterpart in Verus |
|---|---|---|
| `runtime.py` | decorators; removes ghost code at import | `builtin_macros`, ghost erasure |
| `frontend.py`, `typesys.py` | name resolution, types, contracts, call graph | `rust_verify`, rustc |
| `vcgen.py` | proof obligations, ownership, termination | `vir` |
| `smt.py` | axioms for lists, dicts, sets; trigger selection | `vstd`, `vir/prelude`, `triggers_auto` |
| `solve.py` | solver settings, counterexamples | `air` |
| `strict.py`, `audit.py` | is something believed without proof; is the contract too weak | `--no-cheating`; none |
| `prelude.py`, `lib.py` | definition of `sum`; lemmas | `vstd` |

## Taken from Verus

- Three kinds of function: `@verify` (exec), `@spec`, `@proof`.
- Modular checking: a call uses only the contract of the callee.
- Containers are uninterpreted types with quantified axioms. Z3 uses quantifiers only through triggers (MBQI is off).
- Recursive specifications unfold a limited number of times ("fuel").
- Termination through `decreases`, with lexicographic order and a size measure for recursive data.
- Nonlinear arithmetic is off at first. Here it is tried again with it on if a goal fails.

## Different, because Python is not Rust

**Ownership.** Verus relies on Rust's borrow checker, which guarantees that nobody else can change your data. Python has no such guarantee, so `vcgen.py` enforces a small version of it:

- Assigning, storing or returning a mutable variable moves it. The old name is dead.
- Reading a mutable part of something (`row = grid[0]`, `for row in grid`) gives a read-only alias that dies when the owner changes.
- Parameters belong to the caller. They are read-only unless listed in `modifies`.
- An argument being modified may not overlap with another argument.

With these rules a mutable object can be modelled as a plain value, without a model of memory.

**Integers** are unbounded, as in Python, so there are no overflow obligations. `//` and `%` round towards minus infinity.

**Dict order.** `for k in d` visits keys in an unknown order. This is weaker than Python, which promises insertion order, but safe.

**Exceptions** that nobody catches must be ruled out or declared with `raises`. Inside `try`, an operation that can fail splits the analysis in two: one state goes on, the other goes to the handler with everything that was changed up to that point. Points that need care:

- The condition for raising must be exact. `xs[i]` with a negative `i` is refused by pyverus but works in Python, so it never leads to `except IndexError`.
- If a called function raises, the arguments it modifies are unknown in the handler, because it may have stopped halfway. Its `ensures` clauses hold only when it returns.
- A function with `raises(LookupError, ...)` may raise a subclass, so `except KeyError` may or may not catch it. Both are considered.
- A handler never excuses a broken `requires`, a failed proof or a possible `None`.

**Classes.** An object of an ordinary class is modelled as the tuple of its fields, like a dataclass. That is safe because the ownership rules forbid two names for one object, and because `==`, which would ask about identity, is refused. All fields must be set at the top level of `__init__` before `self` is used in any other way, so no half-built object is ever visible.

**Rules.** A `@rule` is assumed for every parameter, for every result of a call and, after a call, for every argument it may have changed. In return it is proved wherever an object leaves the function: as an argument, as a result, as a changed parameter, on normal and exceptional exit. It also counts for objects inside lists, dicts, tuples, unions and fields. It is not assumed for `self` in `__init__`. Rules for classes that contain themselves are refused, because the assumption would need a proof by induction. Verus calls this a type invariant.

**`deque` and `Counter`** are modelled as a list and a dict, but are separate types, so that only operations with the same meaning are accepted. Comparing Counters is refused, because Python treats a missing key and a count of 0 as equal there.

**String methods** are unknown functions with a few facts, such as "`strip` does not make a string longer". So they can be named in contracts, but little can be proved about them.

**Sorting.** Each different key gets its own function `sortby`, with a map from new to old positions. The axioms say that this map is one-to-one, that keys are in order, and that ties keep their order. Only one list satisfies all three, so nothing is lost. `min` and `max` with a key are the first item of such a sort. Variables used in the key are extra arguments of the function. A key may not read the list that `.sort()` is working on, because CPython shows it as empty at that moment.

**Sorting dicts and sets** starts from a list in an unknown order: `slist(s, o)` lists the set `s` in order number `o`, and each run of the code gets a new, unknown `o`. If the key contains the whole item or the dict key, no two items tie and the result does not depend on `o`. Only then can it be named in a contract.

**Tested functions.** `testing.py` turns the contract of a `@tested` function into Python code and lets [Hypothesis](https://hypothesis.readthedocs.io) search for an input that breaks it. It shares the contract language with the verifier, but nothing it finds is used as a proof. For the verifier, `@tested` equals `@trusted`. A test in which no input satisfies `requires` counts as a failure, because nothing was tested.

**Audit.** `audit.py` asks whether a contract leaves something open. First it takes two arbitrary outcomes that both satisfy `ensures` and tries to prove that they are equal. This looks at the contract alone. If that fails, it verifies changed versions of the function. A changed version that verifies is run next to the original on generated inputs, because many changes make no difference, such as `<` instead of `<=` when equal values are treated the same. Only a visible difference is reported. A change can also be rejected because an invariant or `assert` no longer holds, although the contract would allow it. So the absence of findings proves nothing, and the verdicts say so.

**No cheating.** `strict.py` looks only at how a file is written and never influences a proof. `--contract` compares syntax trees, so comments and layout may change. It also refuses new definitions of names that the original uses with their usual meaning, such as a new `max`.

## What you have to trust

A result of "verified" means the contract holds, provided that:

1. pyverus itself is correct, including the axioms in `smt.py`, and so is Z3.
2. Functions marked `@trusted` or `@tested` meet their contracts and raise only what they declare, and every `assume` is true. This includes the contracts for the standard library in `src/pyverus/contracts`. All are listed in the output.
3. Unverified code that calls verified functions respects their contracts: the annotated types, the `requires` clauses, the `@rule`s of objects, and no aliasing between arguments. `PYVERUS_CHECK=1` checks the types and the `requires` clauses that can be executed, but not rules or aliasing.
4. Nobody replaces functions or classes at run time (monkeypatching).
5. The program does not run out of memory or stack. Python's recursion limit is not modelled, so neither is catching `RecursionError` or `MemoryError` with a broad `except Exception`.

pyverus is a young tool and has not been reviewed by verification experts. Do not rely on it for safety-critical code.

## How pyverus is tested

| Suite | Question |
|---|---|
| `test_rejects.py` | Are more than 100 wrong, unsafe or unsupported programs rejected, for the right reason? |
| `test_axioms.py` | Is each axiom for lists, strings, dicts and sets true of random real Python values? |
| `test_differential.py` | On random programs, does the verifier ever contradict CPython? |
| `test_consistency.py` | Do the known facts ever prove `False`, which would make every proof worthless? |
| `test_accepts.py` | Are correct programs proved? |
| `test_classes.py`, `test_classes_cli.py` | The same questions for classes, rules, `deque`, `Counter` and library contracts |
| `test_aliasing.py` | If a part of a container is changed through another name, is that always noticed or refused? |
| `test_library.py` | Are the contracts for the standard library true of the real functions? |
| `test_testing.py` | Does `pyverus test` catch broken NumPy and pandas code, and pass correct code? |
| `test_strict.py` | Is every known way to cheat, or to change a contract, refused? |
| `test_audit.py` | Are weak contracts found, and good ones left alone? |
| `test_cli.py` | Do the command line and the erased programs behave? |

`python tests/test_differential.py 0 500` runs more random programs. The axioms about the size measure (`rank`) are not covered by `test_axioms.py`; they are few and follow Verus' `height` axioms.

## Known gaps, and possible next steps

- Generic classes, inheritance, `Enum`, `Literal`, class variables.
- `defaultdict`, `OrderedDict`, regular expressions.
- Saying in a contract that nothing changed if an exception was raised.
- Showing that `min(words) <= max(words)` says something about their first letters; more facts about string methods.
- Exceptions with data (custom fields, `e.args`), `except*`, `with` for real context managers.
- Sort keys that call `@verify` functions, `sum(d.values())`, and everything that depends on dict order.
- Set and dict comprehensions.
- `float`: this would need either real-number approximations, which are unsound, or Z3's slow exact floats.
- A real editor extension that shows counterexamples; the VS Code tasks show only messages.

## Related work

[Nagini](https://github.com/marcoeilers/nagini) is an established research verifier for Python with a permission-based memory model. It can handle shared mutable data and concurrency, which pyverus rejects. [CrossHair](https://github.com/pschanely/CrossHair) searches for counterexamples to Python contracts instead of proving them, and accepts more of the language.
