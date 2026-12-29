import random as real

from pyverus import *


@trusted
def randint(a: int, b: int) -> int:
    requires(a <= b)
    ensures(lambda r: a <= r <= b)
    return real.randint(a, b)


@trusted
def randrange(stop: int) -> int:
    requires(stop > 0)
    ensures(lambda r: 0 <= r < stop)
    return real.randrange(stop)


@trusted
def choice[T](xs: list[T]) -> T:
    requires(len(xs) > 0)
    ensures(lambda r: r in xs)
    return real.choice(xs)


@trusted
def shuffle[T](xs: list[T]) -> None:
    modifies(xs)
    ensures(permutation(xs, old(xs)))
    real.shuffle(xs)


@trusted
def sample[T](xs: list[T], k: int) -> list[T]:
    requires(0 <= k <= len(xs))
    ensures(lambda r: len(r) == k and all(x in xs for x in r))
    return real.sample(xs, k)


@trusted
def seed(n: int) -> None:
    real.seed(n)
