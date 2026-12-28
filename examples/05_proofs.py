"""Proof techniques: induction, assert, prove-blocks, nonlinear arithmetic, choose."""
from pyverus import *


@spec
def triangle(n: int) -> int:
    decreases(n)
    return 0 if n <= 0 else n + triangle(n - 1)


@proof
def triangle_formula(n: int) -> None:
    requires(n >= 0)
    ensures(2 * triangle(n) == n * (n + 1))
    decreases(n)
    if n > 0:
        triangle_formula(n - 1)
        assert_nonlinear(n * (n + 1) == (n - 1) * n + 2 * n)


@verify
def triangle_fast(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r == triangle(n))
    triangle_formula(n)
    return n * (n + 1) // 2


# `exists k. n == d * k` gives Z3 nothing to search for. Naming the inner condition does:
# whenever is_product(n, d, something) is mentioned, Z3 tries that `something`.
@spec
def is_product(n: int, d: int, k: int) -> bool:
    return n == d * k


@spec
def divides(d: int, n: int) -> bool:
    return exists(lambda k: is_product(n, d, k))


@proof
def divides_sum(d: int, a: int, b: int) -> None:
    requires(divides(d, a) and divides(d, b))
    ensures(divides(d, a + b))
    j = choose(lambda k: is_product(a, d, k))
    k = choose(lambda k: is_product(b, d, k))
    assert_nonlinear(a + b == d * (j + k), a == d * j, b == d * k)
    assert is_product(a + b, d, j + k)


@proof
def sorted_from_neighbours(xs: list[int], i: int, j: int) -> None:
    """Neighbours in order => everything in order, by induction on the distance."""
    requires(forall(lambda k: implies(0 <= k and k + 1 < len(xs), xs[k] <= xs[k + 1])))
    requires(0 <= i <= j < len(xs))
    ensures(xs[i] <= xs[j])
    decreases(j - i)
    if i < j:
        sorted_from_neighbours(xs, i, j - 1)
        assert xs[j - 1] <= xs[j - 1 + 1]


@verify
def check_sorted(xs: list[int]) -> bool:
    ensures(lambda r: r == forall(lambda i, j: implies(0 <= i <= j < len(xs), xs[i] <= xs[j])))
    for i in range(1, len(xs)):
        invariant(forall(lambda k: implies(0 <= k and k + 1 < i, xs[k] <= xs[k + 1])))
        if xs[i - 1] > xs[i]:
            return False
    with prove(forall(lambda i, j: implies(0 <= i <= j < len(xs), xs[i] <= xs[j]))) as (a, b):
        sorted_from_neighbours(xs, a, b)
    return True


@verify
def gcd(a: int, b: int) -> int:
    """This contract is weak on purpose: it shows how to prove that recursion ends, not that the
    result is the greatest common divisor. `pyverus audit` points this out."""
    requires(a > 0 and b >= 0)
    ensures(lambda g: 0 < g <= a)
    decreases(b)
    if b == 0:
        return a
    if a < b:
        return gcd(a, b % a)
    return gcd(b, a % b)


@verify
def percentage(part: int, whole: int) -> int:
    """raises(...) says when an exception is possible; callers must rule it out."""
    raises(ValueError, whole <= 0)
    ensures(lambda r: r == 100 * part // whole)
    if whole <= 0:
        raise ValueError(f"whole must be positive, got {whole}")
    return 100 * part // whole


if __name__ == "__main__":
    print(triangle_fast(100), check_sorted([1, 2, 2]), gcd(12, 18))
