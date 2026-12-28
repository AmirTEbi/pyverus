"""Ordinary code with NumPy and pandas: contracts that are tested, not proved.

Run `pyverus test examples/08_numpy_pandas.py`."""
from typing import Annotated

import numpy as np
import pandas as pd

from pyverus import *
from pyverus.inputs import array, between, columns


# "n" and "m" are sizes. The result must have the same sizes as the input.
@tested
def standardize(x: Annotated[np.ndarray, array("n", "m")]) -> Annotated[np.ndarray, array("n", "m")]:
    """Give every column mean 0 and standard deviation 1; constant columns become 0."""
    requires(len(x) > 0)
    ensures(lambda r: np.isfinite(r).all())
    ensures(lambda r: np.allclose(r.mean(axis=0), 0, atol=1e-6))
    centered = x - x.mean(axis=0)
    # Rounding can leave a tiny spread in a constant column, so compare with the size of the values.
    spread = centered.std(axis=0)
    constant = spread <= 1e-9 * np.abs(x).max(axis=0)
    z = np.where(constant, 0.0, centered / np.where(constant, 1.0, spread))
    return z - z.mean(axis=0)


@tested
def mean_by_group(df: Annotated[pd.DataFrame, columns({"group": str, "value": float})]) -> pd.Series:
    ensures(lambda r: set(r.index) == set(df["group"]))
    ensures(lambda r: all(np.isclose(r[g], df["value"][df["group"] == g].mean()) for g in r.index))
    return df.groupby("group")["value"].mean()


@tested
def add_share(df: Annotated[pd.DataFrame, columns({"count": Annotated[int, between(0, 100)]})]) -> pd.DataFrame:
    """Adds a column; the original table must stay as it was (that is always checked)."""
    requires(df["count"].sum() > 0)
    ensures(lambda r: abs(r["share"].sum() - 1) < 1e-9 and r["count"].equals(df["count"]))
    return df.assign(share=df["count"] / df["count"].sum())


# Changing an argument on purpose has to be declared.
@tested
def clip_in_place(x: Annotated[np.ndarray, array("n")], high: float) -> None:
    modifies(x)
    ensures((x <= high).all() and (x == np.minimum(old(x), high)).all())
    np.minimum(x, high, out=x)


# Simple types on the outside: verified code can call this one, and believes its contract.
@tested
def total(xs: list[int]) -> int:
    ensures(lambda r: r == sum(xs))
    return int(np.sum(xs, dtype=np.int64))


@verify
def total_of_both(xs: list[int], ys: list[int]) -> int:
    ensures(lambda r: r == sum(xs) + sum(ys))
    return total(xs) + total(ys)


if __name__ == "__main__":
    print(standardize(np.array([[1.0, 5.0], [3.0, 5.0]])).tolist())
    print(add_share(pd.DataFrame({"count": [1, 3]}))["share"].tolist(), total_of_both([1, 2], [3]))
