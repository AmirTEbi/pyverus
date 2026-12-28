# Working on pyverus

**The one rule: never accept a wrong program.** Rejecting a correct program is an inconvenience. Accepting a wrong one makes the tool worthless.

For every change to `smt.py` or `vcgen.py`:

1. Add a correct program that should now be proved to `tests/test_accepts.py`.
2. Add similar *wrong* programs that must be rejected to `tests/test_rejects.py`.
3. If it changes what expressions mean, add them to the generator in `tests/test_differential.py`.
4. Run `pytest -q -n 4`, then more random programs: `python tests/test_differential.py 0 500`.

## Making a release

1. Change `__version__` in `src/pyverus/__init__.py`. It is set nowhere else.
2. Add a `## X.Y.Z - date` section to `CHANGELOG.md`.
3. Commit, push to `main`, and wait for the tests to pass.
4. `git tag -a vX.Y.Z -m "pyverus X.Y.Z" && git push origin vX.Y.Z`

GitHub then runs the tests again and publishes the release with the changelog text and an installable package.

Before 1.0: a new minor version (0.**3**.0) for new features or changes in what is accepted, a patch version (0.2.**1**) for fixes.
