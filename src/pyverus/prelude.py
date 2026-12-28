"""Specification of Python built-ins that are easiest to define recursively."""
from pyverus import *


@spec
def seq_sum(xs: list[int]) -> int:
    decreases(len(xs))
    return 0 if len(xs) == 0 else seq_sum(xs[:-1]) + xs[-1]
