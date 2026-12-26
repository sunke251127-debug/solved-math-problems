"""Exact comparisons for the return band, the long rows and the small-e kernel."""
from fractions import Fraction as Q
from functools import lru_cache

from check_single_local import phi, ref
from recovery_bounds import alpha, eta, expl, f


def envelope(i):
    """Evaluate the barrier at i/8."""
    return phi(Q(i - 960, i + 960)) + Q(17360 - 3*i, 16000000)


def check_half_step(i):
    """Enclose the derivative and the barrier on [i/8,(i+4)/8]."""
    a, b = Q(i-960, i+960), Q(i+4-960, i+4+960)
    assert 0 < a < b < Q(54, 100)
    low = 21429 - 8342*b + a*a*(24354 - 12204*b)
    high = 21429 - 8342*a + b*b*(24354 - 12204*a)
    lo = Q(240*64*low, (964+i)**2 * 100000) + Q(3, 2000000)
    hi = Q(240*64*high, (960+i)**2 * 100000) + Q(3, 2000000)
    assert 0 < lo < hi
    assert 0 < envelope(i + 4) < envelope(i) < 1
    if i < 8*225:
        assert Q(38, 100000) < lo and hi < Q(51, 100000)
    else:
        assert ref(123, i, i)[0] < envelope(i + 4)
    return lo


def check_barrier():
    pieces = range(1584, 3200, 4)
    assert (pieces[0], pieces[-1]+4, len(pieces)) == (8*198, 8*400, 404)
    lower_bounds = [check_half_step(i) for i in pieces]
    assert len(lower_bounds) == 404 and min(lower_bounds) > 0
    assert phi(Q(198 - 120, 198 + 120)) > Q(8793, 10000)
    assert ref(123, 1800, 1800)[0] < Q(867, 1000)
    print("PASS comparison curve on 404 half-unit intervals, odd cap 123 from 225")


@lru_cache(None)
def slope(z):
    """-O_123(z)/z, at positive integers only."""
    a, b = 1, 1
    for _ in range(2, 124):
        a, b = b, b + z*a
    return Q(124, 125) * (Q(124 * z**122, b*b) - Q(1, z))


def check_tail():
    p = 381288
    assert slope(400) > Q(29, 10**6) > Q(401, 100) / (Q(2*p, 5) - 1)
    assert f(1.3) * (Q(2, 5) + Q(1, p)) < f(.268) + f(.629)*f(.9)
    assert f(.58)*19 > 9
    assert 5000 * slope(5000) > 100
    assert slope(2400000) > Q(3, 100)
    print("PASS long rows, Fourier comparison beyond 5000 and coefficient tail")


def kernel_box(left, right):
    """Round L0 down, b up. All numbers passed to f are decimal literals."""
    scale = 10**10
    low = Q((f(.9996) * scale / (4*eta(left))).__floor__(), scale)
    high = Q(((right/2 - 1 + alpha(right))*scale).__ceil__(), scale)
    loss = f(1.23)*((f(.752) + f(1.017)*high)**2 +
                    (1 + 2*high**2)*f(4.02))/478
    assert 0 < loss < 1
    factor = f(1.0015)/(1-loss)**2
    for a, b in ((0, 4), (4, 16)):
        z = low * 57600 // b
        assert z > 400
        target = slope(z) * low * 57600 / 241
        for y in (a, b):
            lower_sinh = 1 + Q(y, 6) + Q(y*y, 120)
            upper = (factor-1)*y + f(1.001)*factor/lower_sinh**2
            assert target > upper > 0
            yield target/upper


def check_kernel():
    assert Q(241, 240)*(1 + 2/(expl(Q(8))-1)) < f(1.005)
    ratios = []
    for j in range(26):
        left = f(.35) + Q(j, 2)
        ratios.extend(kernel_box(left, min(left + Q(1, 2), f(13.1))))
    assert len(ratios) == 104 and min(ratios) > f(1.07989)
    print("PASS 104 exact kernel bounds, minimum ratio >", min(ratios)*10**6//1, "/ 10^6")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    check_barrier()
    check_tail()
    check_kernel()
