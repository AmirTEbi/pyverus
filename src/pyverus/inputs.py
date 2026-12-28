"""Describing the inputs of @tested functions, inside ordinary type annotations:

    x: Annotated[np.ndarray, array("n", "m")]
    df: Annotated[pd.DataFrame, columns({"age": int, "city": str})]
    p: Annotated[float, between(0, 1)]

Type checkers see only the first part. A Hypothesis strategy can be used in the same place.
On a return annotation, `array` and `columns` are checked.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Between:
    low: float
    high: float
    nan: bool = False


@dataclass(frozen=True)
class Array:
    dims: tuple
    dtype: object
    low: float | None
    high: float | None
    nan: bool


@dataclass(frozen=True, eq=False)
class Columns:
    types: dict
    missing: bool


def between(low, high, *, nan=False):
    """Numbers from low to high, both included. nan=True adds NaN (for floats)."""
    if not low <= high:
        raise ValueError("between(low, high) needs low <= high")
    return Between(low, high, nan)


def array(*dims, dtype=float, low=None, high=None, nan=False):
    """A NumPy array. Each dimension is a number or a name; the same name always means the same
    size within one call, so array("n", "m") and array("m") fit together. Sizes can be 0."""
    if not all(isinstance(d, (int, str)) for d in dims):
        raise TypeError('array(...) takes sizes: numbers or names, e.g. array("n", 3)')
    return Array(dims, dtype, low, high, nan)


def columns(types, *, missing=False):
    """A pandas DataFrame with these columns, {name: type}. missing=True adds missing values to
    float and str columns. The index is not always 0, 1, 2...: filtered tables have gaps too."""
    return Columns(dict(types), missing)
