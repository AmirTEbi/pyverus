"""The types pyverus understands. Anything outside this list is rejected, never guessed at."""
from __future__ import annotations

from dataclasses import dataclass


class Ty:
    pass


@dataclass(frozen=True)
class Prim(Ty):
    name: str

    def __str__(self):
        return self.name


INT, BOOL, STR, NONE = Prim("int"), Prim("bool"), Prim("str"), Prim("None")
UNKNOWN = Prim("?")  # element type of a bare `[]`, before context fixes it


@dataclass(frozen=True)
class ListT(Ty):
    elem: Ty

    def __str__(self):
        return f"list[{self.elem}]"


@dataclass(frozen=True)
class SetT(Ty):
    elem: Ty

    def __str__(self):
        return f"set[{self.elem}]"


@dataclass(frozen=True)
class DictT(Ty):
    key: Ty
    val: Ty

    def __str__(self):
        return f"dict[{self.key}, {self.val}]"


@dataclass(frozen=True)
class DequeT(Ty):
    """collections.deque. In logic it is the same as a list, but it is a type of its own, because
    Python treats the two differently: they are never equal, and a deque has no slices."""

    elem: Ty

    @property
    def rep(self):
        return ListT(self.elem)

    def __str__(self):
        return f"deque[{self.elem}]"


@dataclass(frozen=True)
class CounterT(Ty):
    """collections.Counter: in logic a dict of counts. Reading an absent key gives 0."""

    elem: Ty

    @property
    def rep(self):
        return DictT(self.elem, INT)

    @property
    def key(self):
        return self.elem

    @property
    def val(self):
        return INT

    def __str__(self):
        return f"Counter[{self.elem}]"


@dataclass(frozen=True)
class TupleT(Ty):
    elems: tuple

    def __str__(self):
        return f"tuple[{', '.join(map(str, self.elems))}]"


@dataclass(frozen=True)
class ClassT(Ty):
    name: str

    def __str__(self):
        return self.name


@dataclass(frozen=True)
class VarT(Ty):
    """A type parameter. Treated as an unknown *immutable* type."""

    name: str

    def __str__(self):
        return self.name


@dataclass(frozen=True)
class UnionT(Ty):
    members: tuple

    def __str__(self):
        return " | ".join(map(str, self.members))


def make_union(members) -> Ty:
    flat = []
    for m in members:
        for x in m.members if isinstance(m, UnionT) else (m,):
            if x not in flat:
                flat.append(x)
    if len(flat) == 1:
        return flat[0]
    # At most one member that is neither None nor a class. This keeps Python's `==`
    # equal to logical equality (e.g. it rules out int | bool, where 1 == True).
    if sum(1 for x in flat if not (x == NONE or isinstance(x, ClassT))) > 1:
        raise ValueError(
            f"union {' | '.join(map(str, flat))}: at most one member may be something other than None or a dataclass"
        )
    if any(isinstance(x, VarT) for x in flat) and any(isinstance(x, ClassT) for x in flat):
        raise ValueError("a type parameter can only be combined with None (it could itself be one of these classes)")
    return UnionT(tuple(sorted(flat, key=str)))


def subst(ty: Ty, m: dict) -> Ty:
    if isinstance(ty, VarT):
        return m.get(ty.name, ty)
    if isinstance(ty, ListT):
        return ListT(subst(ty.elem, m))
    if isinstance(ty, (SetT, DequeT, CounterT)):
        return type(ty)(subst(ty.elem, m))
    if isinstance(ty, DictT):
        return DictT(subst(ty.key, m), subst(ty.val, m))
    if isinstance(ty, TupleT):
        return TupleT(tuple(subst(e, m) for e in ty.elems))
    if isinstance(ty, UnionT):
        return make_union([subst(e, m) for e in ty.members])
    return ty


def has_unknown(ty: Ty) -> bool:
    if ty == UNKNOWN:
        return True
    if isinstance(ty, (ListT, SetT, DequeT, CounterT)):
        return has_unknown(ty.elem)
    if isinstance(ty, DictT):
        return has_unknown(ty.key) or has_unknown(ty.val)
    if isinstance(ty, TupleT):
        return any(map(has_unknown, ty.elems))
    if isinstance(ty, UnionT):
        return any(map(has_unknown, ty.members))
    return False
