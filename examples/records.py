"""User-defined record types: `NamedTuple` and frozen `@dataclass`.

`class Point(NamedTuple)` maps onto the tuple sort — `p.x` is a `.0`
projection and `Point(a, b)` a `×` literal. `@dataclass(frozen=True)`
maps onto an AnTT `record` — `a.balance` is a named projection and
`Account(...)` a `record { … }` literal. Field access works in bodies
and in contracts (`pa.var.p.x`, `pa.var.result.balance`).
"""

from dataclasses import dataclass
from typing import NamedTuple

import pyantt as pa


class Point(NamedTuple):
    x: int
    y: int


@dataclass(frozen=True)
class Account:
    balance: int
    frozen: bool


@pa.contract(ensures=pa.var.result == pa.var.p.x + pa.var.p.y)
def norm(p: Point) -> int:
    return p.x + p.y


@pa.contract(
    requires=pa.var.acc.balance >= 0,
    ensures=(
        pa.var.result.balance
        == pa.var.acc.balance + pa.abs(pa.var.amt),
        pa.var.result.frozen == pa.var.acc.frozen,
    ),
)
def credit(acc: Account, amt: int) -> Account:
    return Account(acc.balance + abs(amt), acc.frozen)


@pa.contract(
    requires=pa.var.a.balance >= 0,
    ensures=pa.var.result == pa.var.a.balance + pa.var.b.balance,
)
def merge(a: Account, b: Account) -> int:
    return a.balance + b.balance
