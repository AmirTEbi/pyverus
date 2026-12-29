import math as real

from pyverus import *


@trusted
def isqrt(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r >= 0 and r * r <= n and n < (r + 1) * (r + 1))
    return real.isqrt(n)


@trusted
def gcd(a: int, b: int) -> int:
    ensures(lambda r: r >= 0 and (r == 0) == (a == 0 and b == 0))
    ensures(lambda r: implies(r > 0, a % r == 0 and b % r == 0))
    ensures(lambda r: all(implies(a % d == 0 and b % d == 0, d <= r or r == 0) for d in range(1, abs(a) + abs(b) + 1)))
    return real.gcd(a, b)


@trusted
def factorial(n: int) -> int:
    requires(n >= 0)
    ensures(lambda r: r >= 1 and r >= n)
    return real.factorial(n)


@trusted
def comb(n: int, k: int) -> int:
    requires(n >= 0 and k >= 0)
    ensures(lambda r: r >= 0 and (r == 0) == (k > n))
    ensures(lambda r: implies(k == 0 or k == n, r == 1))
    return real.comb(n, k)
