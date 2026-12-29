import pyantt as pa

v = pa.var


@pa.contract(
    requires=v.x > 0,
    ensures=v.result == pa.some(1),
)
def sign(x: int) -> int | None:
    """`int | None` (= `Optional[int]`) lowers to `Option ℤ`; `return 1` is
    the subset's implicit `some` wrap, `return None` is `none`."""
    if x > 0:
        return 1
    if x < 0:
        return -1
    return None


@pa.contract(
    requires=pa.is_none(v.o),
    ensures=v.result == 7,
)
def absent(o: int | None) -> int:
    """`o is None` is a Bool test (`Option-elim`); `pa.is_none`/`pa.is_some`
    are its contract-level counterparts."""
    if o is None:
        return 7
    return 3


@pa.contract(ensures=v.result == v.o)
def roundtrip(o: int | None) -> int | None:
    if o is not None:
        return o
    return None
