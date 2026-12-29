import bisect as real

from pyverus import *


@trusted
def bisect_left(a: list[int], x: int) -> int:
    requires(all(a[i] <= a[j] for j in range(len(a)) for i in range(j)))
    ensures(lambda r: 0 <= r <= len(a))
    ensures(lambda r: all(a[i] < x for i in range(r)) and all(a[i] >= x for i in range(r, len(a))))
    return real.bisect_left(a, x)


@trusted
def bisect_right(a: list[int], x: int) -> int:
    requires(all(a[i] <= a[j] for j in range(len(a)) for i in range(j)))
    ensures(lambda r: 0 <= r <= len(a))
    ensures(lambda r: all(a[i] <= x for i in range(r)) and all(a[i] > x for i in range(r, len(a))))
    return real.bisect_right(a, x)


@trusted
def bisect(a: list[int], x: int) -> int:
    requires(all(a[i] <= a[j] for j in range(len(a)) for i in range(j)))
    ensures(lambda r: 0 <= r <= len(a))
    ensures(lambda r: all(a[i] <= x for i in range(r)) and all(a[i] > x for i in range(r, len(a))))
    return real.bisect(a, x)


@trusted
def insort(a: list[int], x: int) -> None:
    requires(all(a[i] <= a[j] for j in range(len(a)) for i in range(j)))
    modifies(a)
    ensures(all(a[i] <= a[j] for j in range(len(a)) for i in range(j)))
    ensures(permutation(a, old(a) + [x]))
    real.insort(a, x)
