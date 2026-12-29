"""Ordinary classes, rules that must always hold, and contracts for the standard library."""
from collections import Counter, deque
from collections.abc import Iterable

from pyverus import *


class NotEnoughMoney(Exception):
    pass


class Account:
    @verify
    def __init__(self, owner: str) -> None:
        ensures(self.owner == owner and self._balance == 0 and self._history == [])
        self.owner = owner
        self._balance = 0
        self._history: list[int] = []

    # A @rule holds for every Account, always. Methods may break it for a moment,
    # but it has to hold again when they return, when they raise, and when they call something.
    @rule
    def never_negative(self) -> bool:
        return self._balance >= 0

    @property
    @verify
    def balance(self) -> int:
        ensures(lambda r: r == self._balance)
        return self._balance

    @verify
    def deposit(self, amount: int) -> None:
        requires(amount > 0)
        modifies(self)
        ensures(self._balance == old(self._balance) + amount)
        ensures(self._history == old(self._history) + [amount] and self.owner == old(self.owner))
        self._balance += amount
        self._history.append(amount)

    @verify
    def withdraw(self, amount: int) -> None:
        requires(amount > 0)
        modifies(self)
        raises(NotEnoughMoney, amount > self._balance)
        ensures(self._balance == old(self._balance) - amount)
        ensures(self._history == old(self._history) + [-amount] and self.owner == old(self.owner))
        if amount > self._balance:  # without this check, never_negative cannot be proved
            raise NotEnoughMoney(f"{self.owner} has {self._balance}")
        self._balance -= amount
        self._history.append(-amount)


@verify
def total(accounts: list[Account]) -> int:
    ensures(lambda r: r >= 0)  # follows from the rule of each account
    t = 0
    for a in accounts:
        invariant(t >= 0)
        t += a.balance
    return t


class Queue:
    """First in, first out, with a maximum length."""

    @verify
    def __init__(self, size: int) -> None:
        requires(size > 0)
        ensures(self.size == size and len(self._items) == 0)
        self.size = size
        self._items: deque[str] = deque()

    @rule
    def never_too_long(self) -> bool:
        return len(self._items) <= self.size

    @verify
    def __len__(self) -> int:
        ensures(lambda r: r == len(self._items))
        return len(self._items)

    @verify
    def put(self, item: str) -> bool:
        """False if the queue is full."""
        modifies(self)
        ensures(self.size == old(self.size))
        ensures(lambda ok: ok == (len(old(self._items)) < self.size))
        ensures(lambda ok: list(self._items) == list(old(self._items)) + ([item] if ok else []))
        if len(self._items) >= self.size:
            return False
        self._items.append(item)
        return True

    @verify
    def get(self) -> str:
        requires(len(self._items) > 0)
        modifies(self)
        ensures(lambda r: [r] + list(self._items) == list(old(self._items)) and self.size == old(self.size))
        item = self._items.popleft()
        return item


@verify
def most_frequent(words: Iterable[str]) -> str:
    requires(len(words) > 0)
    ensures(lambda r: r in words and all(words.count(w) <= words.count(r) for w in words))
    top = Counter(words).most_common(1)
    assert words[0] in Counter(words)  # so the counter is not empty
    return top[0][0]


if __name__ == "__main__":
    a = Account("Ann")
    a.deposit(50)
    a.withdraw(20)
    q = Queue(1)
    print(a.balance, total([a, Account("Bob")]), q.put("x"), q.put("y"), len(q), q.get(), most_frequent(["b", "a", "b"]))
