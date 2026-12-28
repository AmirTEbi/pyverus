"""First steps: contracts on small functions. Read this file top to bottom."""
from pyverus import *


@verify
def absolute(x: int) -> int:
    ensures(lambda r: r >= 0 and (r == x or r == -x))
    if x < 0:
        return -x
    return x


@verify
def average(a: int, b: int) -> int:
    requires(a <= b)
    ensures(lambda m: a <= m <= b)
    return a + (b - a) // 2


@verify
def max_of(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda m: m in xs)
    ensures(lambda m: all(x <= m for x in xs))
    best = xs[0]
    for i in range(1, len(xs)):
        invariant(best in xs)
        invariant(all(xs[j] <= best for j in range(i)))
        if xs[i] > best:
            best = xs[i]
    return best


@verify
def total(xs: list[int]) -> int:
    ensures(lambda r: r == sum(xs))
    acc = 0
    for x in xs:
        invariant(lambda k: acc == sum(xs[:k]))  # k = number of finished iterations
        acc += x
    return acc


# A specification function is pure mathematics; it is never executed.
@spec
def fib(n: int) -> int:
    decreases(n)
    return n if n <= 1 else fib(n - 1) + fib(n - 2)


@verify
def fast_fib(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r == fib(n))
    a, b = 0, 1
    for i in range(n):
        invariant(a == fib(i) and b == fib(i + 1))
        a, b = b, a + b
    return a


if __name__ == "__main__":
    print(absolute(-3), average(2, 9), max_of([3, 9, 2]), total([1, 2, 3]), fast_fib(50))
