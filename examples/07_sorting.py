"""Sorting, min and max with a key: records, dicts, several criteria, ties, and what callers can rely on."""
from dataclasses import dataclass

from pyverus import *


@dataclass(frozen=True)
class Person:
    name: str
    age: int


@verify
def by_age(people: list[Person]) -> list[Person]:
    # The shortest complete promise: "this is what sorted() gives". Callers then know everything.
    ensures(lambda r: r == sorted(people, key=lambda p: p.age))
    return sorted(people, key=lambda p: p.age)


@verify
def oldest(people: list[Person]) -> Person:
    requires(len(people) > 0)
    ensures(lambda r: r in people and all(p.age <= r.age for p in people))
    return sorted(people, key=lambda p: p.age, reverse=True)[0]


# A tuple key sorts by the first part, then the second. Here: oldest first, then by name.
@verify
def rank(people: list[Person]) -> None:
    modifies(people)
    ensures(permutation(people, old(people)))
    ensures(all(people[i].age >= people[j].age for j in range(len(people)) for i in range(j)))
    ensures(all(implies(people[i].age == people[j].age, people[i].name <= people[j].name) for j in range(len(people)) for i in range(j)))
    people.sort(key=lambda p: (-p.age, p.name))


# Items with equal keys keep their original order, also with reverse=True.
@verify
def ties(a: str, b: str) -> None:
    requires(len(a) == len(b))
    assert sorted([a, b], key=len) == [a, b]
    assert sorted([a, b], key=len, reverse=True) == [a, b]


# The key may use other variables, and must not fail for any item.
@verify
def by_score(names: list[str], score: dict[str, int]) -> list[str]:
    raises(KeyError, not all(n in score for n in names))
    ensures(lambda r: permutation(r, names))
    return sorted(names, key=lambda n: score[n], reverse=True)


@verify
def closest(xs: list[int], target: int) -> int:
    requires(len(xs) > 0)
    ensures(lambda r: r in xs and all(abs(r - target) <= abs(x - target) for x in xs))
    return sorted(xs, key=lambda x: abs(x - target))[0]


# Dicts: equal values could come in any order, so ties are broken with the (unique) dict key.
@verify
def ranking(score: dict[str, int]) -> list[tuple[str, int]]:
    ensures(lambda r: r == sorted(score.items(), key=lambda kv: (-kv[1], kv[0])))
    ensures(lambda r: len(r) == len(score) and all(k in score and score[k] == v for k, v in r))
    return sorted(score.items(), key=lambda kv: (-kv[1], kv[0]))


@verify
def winner(score: dict[str, int]) -> str | None:
    ensures(lambda r: iff(r is None, len(score) == 0))
    ensures(lambda r: r is None or r in score and all(score[k] <= score[r] for k in score))
    return max(score, key=lambda k: score[k], default=None)


@verify
def position_of_smallest(xs: list[int]) -> int:
    requires(len(xs) > 0)
    ensures(lambda i: 0 <= i < len(xs) and all(xs[i] <= x for x in xs))
    return min(range(len(xs)), key=lambda i: xs[i])


if __name__ == "__main__":
    team = [Person("Ann", 31), Person("Bo", 45), Person("Cy", 31)]
    print(by_age(team), oldest(team).name, closest([1, 8, 12], 9))
    rank(team)
    print([p.name for p in team], by_score(["a", "b"], {"a": 1, "b": 2}))
    print(ranking({"x": 1, "b": 7, "a": 7}), winner({"x": 1, "y": 3}), winner({}), position_of_smallest([4, 2, 9]))
