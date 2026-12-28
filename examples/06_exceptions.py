"""Exceptions: catching them, declaring them, and cleaning up with finally."""
from dataclasses import dataclass

from pyverus import *


class NotEnoughMoney(Exception):
    """Your own exceptions work too, if the class body is only this."""


@verify
def lookup(table: dict[str, int], key: str, default: int) -> int:
    ensures(lambda r: r == (table[key] if key in table else default))
    try:
        return table[key]
    except KeyError:
        return default


@verify
def mean(xs: list[int]) -> int | None:
    ensures(lambda r: iff(r is None, len(xs) == 0))
    try:
        return sum(xs) // len(xs)
    except ZeroDivisionError:
        return None


# raises(E, condition): E can happen only if the condition holds.
# The second promise tells callers that a normal return means the balance was sufficient.
@verify
def withdraw(balance: int, amount: int) -> int:
    requires(amount >= 0)
    raises(NotEnoughMoney, amount > balance)
    ensures(lambda r: r == balance - amount and r >= 0)
    if amount > balance:
        raise NotEnoughMoney(f"{amount} > {balance}")
    return balance - amount


@verify
def pay_all(balance: int, bills: list[int]) -> tuple[int, int]:
    """Pay what we can; returns the money left and the number of unpaid bills."""
    requires(balance >= 0 and all(b >= 0 for b in bills))
    ensures(lambda r: 0 <= r[0] <= balance and 0 <= r[1] <= len(bills))
    left, unpaid = balance, 0
    for bill in bills:
        invariant(lambda k: 0 <= left <= balance and 0 <= unpaid <= k)
        try:
            left = withdraw(left, bill)
        except NotEnoughMoney as e:
            print("skipped:", e)
            unpaid += 1
    return left, unpaid


@dataclass
class Door:
    open: bool
    visits: int


@verify
def visit(door: Door, rooms: list[int], i: int) -> int:
    """The door is closed again on every way out, including the exception."""
    requires(not door.open and i >= 0)
    modifies(door)
    raises(IndexError, i >= len(rooms))
    ensures(lambda r: r == rooms[i] and not door.open)
    door.open = True
    try:
        door.visits += 1
        return rooms[i]
    finally:
        door.open = False


if __name__ == "__main__":
    print(lookup({"a": 1}, "b", 0), mean([]), mean([1, 2, 6]), pay_all(10, [4, 9, 5]))
    d = Door(False, 0)
    try:
        visit(d, [1], 3)
    except IndexError:
        print(d)
