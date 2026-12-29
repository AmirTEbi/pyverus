"""A few proved lemmas about lists. Use with `from pyverus.lib import sum_concat`."""
from pyverus import *


@spec
def is_heap(xs: list[int]) -> bool:
    """The order that heapq works with: no item is smaller than the one above it."""
    return all(xs[(i - 1) // 2] <= xs[i] for i in range(1, len(xs)))


@proof
def sum_concat(xs: list[int], ys: list[int]) -> None:
    """sum(xs + ys) == sum(xs) + sum(ys)"""
    ensures(sum(xs + ys) == sum(xs) + sum(ys))
    decreases(len(ys))
    if len(ys) == 0:
        assert xs + ys == xs
    else:
        sum_concat(xs, ys[:-1])
        assert (xs + ys)[:-1] == xs + ys[:-1]


@proof
def sum_bounds(xs: list[int], lo: int, hi: int) -> None:
    """If every element is in lo..hi, the sum is in len*lo..len*hi."""
    requires(all(lo <= x <= hi for x in xs))
    ensures(len(xs) * lo <= sum(xs) <= len(xs) * hi)
    decreases(len(xs))
    if len(xs) > 0:
        sum_bounds(xs[:-1], lo, hi)
        n = len(xs[:-1])
        assert_nonlinear(len(xs) * lo == n * lo + lo, len(xs) == n + 1)
        assert_nonlinear(len(xs) * hi == n * hi + hi, len(xs) == n + 1)


@proof
def mul_monotone(a: int, b: int, c: int) -> None:
    """a <= b and c >= 0 imply a*c <= b*c"""
    requires(a <= b and c >= 0)
    ensures(a * c <= b * c)
    assert_nonlinear(a * c <= b * c, a <= b, c >= 0)
