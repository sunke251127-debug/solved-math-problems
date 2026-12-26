"""No new safe score above 123 on the extended window [200,231]."""
from functools import lru_cache
from math import comb, factorial
from single_witness import Q, density, ref
from two_audit import times, minus

P0 = 381289
K = 125
LENGTH = 25
ORDER = 4
WIDTH = 2*LENGTH - 1


@lru_cache(None)
def elementary(d):
    e = [1, 0, 0, 0]
    for j in range(d):
        for i in range(3, 0, -1):
            e[i] += j*e[i-1]
    return e


def row(i, lower):
    """Bound by a polynomial in y=P0/p and lambda. Use a common scale."""
    a = [[0]*LENGTH for _ in range(ORDER+1)]
    for mark in (0, 1):
        for g in range(LENGTH):
            q = i-mark-2*g
            d = q+i-1
            assert q >= LENGTH-g and d >= 4 and comb(d, 2) < P0
            scale = factorial(2*K+3)//factorial(d)*comb(i-mark-g, g)
            for h in range(LENGTH-g):
                base = LENGTH-g-h
                factor = (-1)**h*comb(q, h)*scale
                stop = 3 if (factor > 0) == lower else 2
                for b in range(stop+1):
                    a[b+mark][g] += (factor*(-1)**b*elementary(d)[b] *
                                     base**(d-b)*P0**(ORDER-b-mark))
    for col in zip(*a):
        assert col[0] + sum(min(0, x) for x in col[1:]) > 0
    return a


def product_rows(a, b):
    c = [[0]*WIDTH for _ in range(2*ORDER+1)]
    for i, x in enumerate(a):
        for h, y in enumerate(b):
            c[i+h] = minus(c[i+h], times(x, y), -1)
    return c


def bernstein(a):
    """Coefficients of (1+t)^d f((200+231t)/(1+t)), d=len(a)-1."""
    out = [a[-1]]
    for i, x in enumerate(reversed(a[:-1]), 1):
        out = minus(times(out, [200, 231]), [comb(i, h)*x for h in range(i+1)], -1)
    return out


def finite():
    # Scores K-1, K, K+1 in direction I have tiling rows K, K+1, K+2.
    mid = row(K+1, False)
    square = product_rows(mid, mid)
    adjacent = product_rows(row(K, True), row(K+2, True))
    c = [comb(K-g, g) for g in range(K//2+1)]
    mass = times(c, c)
    e = (K+1)*(K+2)
    r = [(e-K-1)*x for x in mass] + [(K+1)**2]
    s = [e*x for x in mass]
    assert ref(124, 1600) == ref(125, 1600) < Q(125, 126)
    coeff = [bernstein(minus(times(s, a), times(r, b))) for a, b in zip(adjacent, square)]
    assert len(coeff) == 9 and all(len(line) == 174 for line in coeff)
    for col in zip(*coeff):
        assert col[0] + sum(min(0, x) for x in col[1:]) > 0
    print("PASS K=124,125: k=125 n=25P+1 on [200,231], 174 positive Bernstein bounds, 0<=P0/P<=1")


def infinite():
    lo = 200*Q(P0, P0+1)**2
    h = density(Q(13173, 1000), lo, Q(200))
    assert h < Q(8914, 10000) < ref(126, 1800)
    print("PASS K>=126: density < 0.8914 < D_126(225), and uniform density bound for all Lambda>=200")
    for scale, t, guard in ((225, 13309, 88005), (231, 13340, 87755)):
        h = density(Q(t, 1000), scale*Q(P0, P0+1)**2, Q(scale))
        assert h < Q(guard, 100000) < ref(126, 8*231)
        print("PASS all Lambda >=",scale,"density <",Q(guard, 100000),"< D_126(231)")
    assert ref(124, 8*200) > Q(92, 100)
    x = Q(1, 4)
    a = 93055+x*(-21429+x*(4171+x*(-8118+3051*x)))+81
    assert a > 87920
    print("PASS separation at lambda=200: A1 > 0.8792, D124 > 0.92")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    finite()
    infinite()
