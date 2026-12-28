"""Loops over lists: binary search, sorting in place, merging."""
from pyverus import *


@spec
def is_sorted(xs: list[int]) -> bool:
    return forall(lambda i, j: implies(0 <= i <= j < len(xs), xs[i] <= xs[j]))


@verify
def binary_search(xs: list[int], target: int) -> int | None:
    requires(is_sorted(xs))
    ensures(lambda r: implies(r is None, target not in xs))
    ensures(lambda r: implies(r is not None, 0 <= r < len(xs) and xs[r] == target))
    lo, hi = 0, len(xs)
    while lo < hi:
        invariant(0 <= lo <= hi <= len(xs))
        invariant(all(xs[i] < target for i in range(lo)))
        invariant(all(target < xs[i] for i in range(hi, len(xs))))
        decreases(hi - lo)
        mid = (lo + hi) // 2
        if xs[mid] == target:
            return mid
        if xs[mid] < target:
            lo = mid + 1
        else:
            hi = mid
    return None


@verify
def selection_sort(xs: list[int]) -> None:
    modifies(xs)
    ensures(is_sorted(xs))
    ensures(permutation(xs, old(xs)))
    n = len(xs)
    for i in range(n):
        invariant(len(xs) == n and permutation(xs, old(xs)))
        invariant(forall(lambda a, b: implies(0 <= a < i and a <= b < n, xs[a] <= xs[b])))
        smallest = i
        for j in range(i + 1, n):
            invariant(i <= smallest < n)
            invariant(all(xs[smallest] <= xs[k] for k in range(i, j)))
            if xs[j] < xs[smallest]:
                smallest = j
        xs[i], xs[smallest] = xs[smallest], xs[i]


@verify
def merge(a: list[int], b: list[int]) -> list[int]:
    requires(is_sorted(a) and is_sorted(b))
    ensures(lambda r: is_sorted(r) and permutation(r, a + b))
    out: list[int] = []
    i, j = 0, 0
    while i < len(a) or j < len(b):
        invariant(0 <= i <= len(a) and 0 <= j <= len(b))
        invariant(len(out) == i + j)
        invariant(is_sorted(out))
        invariant(forall(lambda p, q: implies(0 <= p < len(out) and i <= q < len(a), out[p] <= a[q])))
        invariant(forall(lambda p, q: implies(0 <= p < len(out) and j <= q < len(b), out[p] <= b[q])))
        invariant(permutation(out, a[:i] + b[:j]))
        decreases(len(a) - i + len(b) - j)
        if j == len(b) or (i < len(a) and a[i] <= b[j]):
            out.append(a[i])
            i += 1
        else:
            out.append(b[j])
            j += 1
    return out


@verify
def merge_sort(xs: list[int]) -> list[int]:
    ensures(lambda r: is_sorted(r) and permutation(r, xs))
    decreases(len(xs))
    if len(xs) <= 1:
        return xs.copy()
    mid = len(xs) // 2
    return merge(merge_sort(xs[:mid]), merge_sort(xs[mid:]))


if __name__ == "__main__":
    data = [5, 2, 8, 2, 9, 1]
    print(merge_sort(data), binary_search([1, 3, 5, 7], 5))
    selection_sort(data)
    print(data)
