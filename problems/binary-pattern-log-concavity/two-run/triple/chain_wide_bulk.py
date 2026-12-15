"""Cover all q >= 9 by two compact parameter charts. See chains-uniform.md."""

from chain_bulk import exp_lower
from chain_wide_derivatives import angular, tilt
from chain_wide_edges import MID, LARGE_MID, SPLIT
from chain_wide_integral import sufficient, tails
from chain_wide_moments import compact, distant, join
from edges import require
from rigorous import ONE, S, ZERO, Interval


def midpoint(x):
    i = (x.a+x.b)//2
    require(x.a < i < x.b, "interval too short")
    return Interval(x.a, i), Interval(i, x.b)


def test(data, high, mid, far):
    table = tilt(data, high, mid, far)
    for radius in ((54, 50) if table[-3] < 88 else (45, 51)):
        a = radius*ONE/100
        if sufficient(*table[-4:], *angular(table, a), a, tails(table, a)):
            return True
    return False


def compact_box(p, omega, high, mid, depth=0):
    try:
        if test(compact(p, omega), high, mid, False):
            return 1
    except ArithmeticError:
        if depth >= 30:
            raise
    require(depth < 30, p, omega, high, mid)
    if (p.b-p.a)*(omega.b+S) > (omega.b-omega.a)*S//8:
        return sum(compact_box(x, omega, high, mid, depth+1) for x in midpoint(p))
    return sum(compact_box(p, x, high, mid, depth+1) for x in midpoint(omega))


def distant_box(t, high, depth=0):
    try:
        if test(distant(t), high, MID, True):
            return 1
    except ArithmeticError:
        if depth >= 24:
            raise
    require(depth < 24, t, high)
    return sum(distant_box(x, high, depth+1) for x in midpoint(t))


def small_t():
    # See the elementary estimates at t <= 1/25 in the proof.
    T, a = 81, 29*ONE/50
    tail = 30*(T*ONE).sqrt()/exp_lower(12*ONE*(T-1)/100)
    require(sufficient(ONE/20, T, join(ZERO, ONE/9), ONE/100, 6*ONE/25,
                       3*ONE/25, ONE/4, 2*ONE, 2*ONE, a, tail), "small t")


def verify():
    small_t()
    total = 0
    for high in (False, True):
        far = distant_box(join(ONE/25, ONE), high)
        total += far
        print(f"High={high}, distant: {far:,} intervals.", flush=True)
        for label, ps, mid in (
            ("finite", [ONE/(q+1) for q in range(9, SPLIT)], LARGE_MID),
            ("unbounded", [join(ZERO, ONE/(SPLIT+1))], MID),
        ):
            count = 0
            for p in ps:
                for i, j in ((0, 4), (4, 8), (8, 16), (16, 32)):
                    count += compact_box(p, Interval(i*S, j*S), high, mid)
            total += count
            print(f"High={high}, {label}: {count:,} boxes.", flush=True)
    print(f"{total:,} rational boxes cover all q >= 9.", flush=True)
    return total


if __name__ == "__main__":
    verify()
