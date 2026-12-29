"""Contracts for parts of the standard library. `from math import gcd` in a verified file uses
the contract of `gcd` in contracts/math.py. The real function is what runs.

These contracts are believed, not proved. tests/test_library.py tries each one on many inputs."""
