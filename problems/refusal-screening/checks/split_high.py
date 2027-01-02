"""Independent replay of the bounded local inequalities for capped pairs.

These are numerical comparisons, not an enumeration of hypergraphs.
The rational and scaled-integer computations use different formulas.
See SplitHighParameters.lean for the full domain of the comparisons.
Run with Python 3.10+ and assertions enabled.
"""
from collections import Counter
from fractions import Fraction as Q


N = 2**40


def check(t, c, w, d, D, h, X, Y, Z, L, count):
    B = t+c-1
    A = t+1+c*t*(t+1)//2
    assert 1 <= w <= c and h+w == B+2
    assert 4 <= t and 2 <= c and 2*c <= t+1
    assert d <= D <= h-1 and D >= 2
    assert Y+Z+d+1 == X+Z+D+1 == h and X < d
    if d == 1:
        assert L+w+c*D >= c*t+c+1 and 1 <= L <= D
    else:
        assert (d+D > t and X > 0) or c*t <= c*D+Y
        if X+Y+Z == 0:
            assert d == D == h-1
            count['zero deficits'] += 1
            val = 2*Q(A, h*(h-1))-w-Q(2, h-1)
            assert val >= 0 and (val == 0) == (w == c)
            return
    # Fractions. Recompute the best possible split for every integer
    # outside-neighbour count, with no endpoint shortcut.
    def extra(a, x, y):
        k = h+a
        return Q(2*y, (x+y)*k*(k-1)*(k-2))

    def rival(x, b, minimum=1):
        return min(extra(a, x, max(a+1, minimum)) for a in range(B-b+1))

    gain = Q(2, h*(h-1)) + Z*extra(B, 0, 2)*2
    if d == 1:
        gain += Q(L-1, h*(h-1)*(h-L)) + (D-L)*rival(1, D, 2)
        count['leaves'] += 1
    else:
        gain += X*rival(D, d) + Y*rival(d, D)
        count['other'] += 1
    assert A*gain > w+Q(1, d)+Q(1, D)

    # Integers. Round each basic probability down separately, as in Lean.
    def cub(x):
        return x*(x-1)*(x-2)

    def score(x, a):
        return 2*(a+1)*N//((x+a+1)*cub(h+a))

    def limit(x, y, u=0):
        return min(score(x, u), score(x, B-y))

    cash = N//(h*(h-1)) + Z*(4*N//cub(h+B))
    if d == 1:
        cash += N//(h*(h-L)) + (D-L)*limit(1, D, 1)
    else:
        cash += N//(h*(h-1)) + X*limit(D, d) + Y*limit(d, D)
    assert (w*d*D+D+d)*N < A*cash*d*D
    assert Q(cash, N) <= gain


def tangents():
    # Decimal entries in the paper are exact. Check both endpoint
    # bounds and the weakest permissible linear lower bound.
    def limit(r):
        return min(Q(4, 3)*Q(32, 33)**3, 2*(32*r+1)/(32*r+2)/(1+r)**3)

    for eta, r in ((Q(25, 18), Q(29, 100)), (Q(5, 3), Q(36, 100))):
        assert eta*min(Q(32, 33), limit(r)) >= Q(7, 6)
        assert (1-r-Q(1, 32))/6 > r*(Q(21, 20)-eta/2)

    low = 0
    for end, rate, slope in (
        (150, 1120, 1080), (170, 1080, 1320), (190, 1035, 1390),
        (215, 985, 1480), (260, 900, 1580), (360, 730, 1840),
    ):
        r, k, q = (Q(i, 1000) for i in (end, rate, slope))
        assert low < r and r >= Q(1, 32)
        assert k <= limit(r) and k < Q(32, 33)*q*q
        first = (Q(32, 33)*q*q-k)*max(0, 2*low-Q(1, 16))
        second = (k-1)*(1-r-Q(1, 32) if k >= 1 else 1-low)
        margin = first+second-Q(32, 33)*(q-1)**2-Q(11, 20)*r
        assert margin > Q(7, 1000)
        low = r
    assert low >= (1+Q(2, 32))/3


def main():
    if not __debug__:
        raise RuntimeError("do not use -O")
    tangents()
    count = Counter()
    for t in range(4, 31):
        for c in range(2, (t+1)//2+1):
            B = t+c-1
            if B >= 32:
                continue
            for w in range(1, c+1):
                h = t+c+1-w
                for D in range(2, h):
                    for L in range(1, D+1):
                        if L+w+c*D >= c*t+c+1:
                            check(t, c, w, 1, D, h, 0, D-1, h-D-1, L, count)
                    if B >= 16:
                        continue
                    for d in range(2, D+1):
                        for r in range(d):
                            X, Y, Z = d-1-r, D-1-r, h-d-D+r
                            if Z >= 0 and ((d+D > t and X) or c*t <= c*D+Y):
                                check(t, c, w, d, D, h, X, Y, Z, None, count)
    assert count == {'other': 8425, 'leaves': 59874, 'zero deficits': 88}
    print(dict(count))


if __name__ == "__main__":
    main()
