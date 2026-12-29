"""The precondition uses `is_heap`; get it with `from pyverus.lib import is_heap`."""
import heapq as real

from pyverus import *
from pyverus.lib import is_heap


@trusted
def heapify(h: list[int]) -> None:
    modifies(h)
    ensures(is_heap(h))
    ensures(permutation(h, old(h)))
    real.heapify(h)


@trusted
def heappush(h: list[int], x: int) -> None:
    requires(is_heap(h))
    modifies(h)
    ensures(is_heap(h))
    ensures(permutation(h, old(h) + [x]))
    ensures(x in h and all(y in h for y in old(h)) and all(y == x or y in old(h) for y in h))
    real.heappush(h, x)


@trusted
def heappop(h: list[int]) -> int:
    requires(is_heap(h) and len(h) > 0)
    modifies(h)
    ensures(is_heap(h))
    ensures(lambda r: permutation(old(h), h + [r]))
    ensures(lambda r: r in old(h) and all(y in old(h) for y in h) and all(y == r or y in h for y in old(h)))
    ensures(lambda r: all(r <= x for x in old(h)))
    return real.heappop(h)
