"""Dataclasses, unions, pattern matching and recursion on trees."""
from __future__ import annotations

from dataclasses import dataclass, field

from pyverus import *


@dataclass
class Stack:
    items: list[int] = field(default_factory=list)

    @verify
    def push(self, x: int) -> None:
        modifies(self)
        ensures(self.items == old(self.items) + [x])
        self.items.append(x)

    @verify
    def pop(self) -> int:
        requires(len(self.items) > 0)
        modifies(self)
        ensures(lambda r: old(self.items) == self.items + [r])
        return self.items.pop()


@verify
def stack_demo() -> int:
    ensures(lambda r: r == 2)
    s = Stack()
    s.push(1)
    s.push(2)
    top = s.pop()
    assert s.items == [1]
    return top


@dataclass(frozen=True)
class Leaf:
    pass


@dataclass(frozen=True)
class Node:
    left: Tree
    value: int
    right: Tree


Tree = Leaf | Node


@spec
def size(t: Tree) -> int:
    decreases(t)
    match t:
        case Leaf():
            return 0
        case Node(l, _, r):
            return size(l) + 1 + size(r)


@spec
def mirror(t: Tree) -> Tree:
    decreases(t)
    match t:
        case Leaf():
            return t
        case Node(l, v, r):
            return Node(mirror(r), v, mirror(l))


# A lemma. Its body is the proof: calling itself is using the induction hypothesis.
@proof
def mirror_twice(t: Tree) -> None:
    ensures(mirror(mirror(t)) == t)
    ensures(size(mirror(t)) == size(t))
    decreases(t)
    match t:
        case Node(l, _, r):
            mirror_twice(l)
            mirror_twice(r)


@verify
def flip(t: Tree) -> Tree:
    ensures(lambda r: r == mirror(t) and size(r) == size(t))
    decreases(t)
    mirror_twice(t)
    match t:
        case Node(l, v, r):
            return Node(flip(r), v, flip(l))
        case _:
            return Leaf()


@dataclass
class Account:
    owner: str
    balance: int


@verify
def transfer(src: Account, dst: Account, amount: int) -> None:
    requires(0 <= amount <= src.balance)
    modifies(src, dst)
    ensures(src.balance >= 0)
    ensures(src.balance + dst.balance == old(src.balance + dst.balance))
    ensures(src.owner == old(src.owner) and dst.owner == old(dst.owner))
    src.balance -= amount
    dst.balance += amount


if __name__ == "__main__":
    print(stack_demo(), flip(Node(Node(Leaf(), 1, Leaf()), 2, Leaf())))
    a, b = Account("ann", 10), Account("bob", 5)
    transfer(a, b, 4)
    print(a, b)
