"""Constant middle counts versus the long-string threshold.
No third-party package required. See 07-search-flat.md.
"""
from fractions import Fraction as Q
from math import comb

from critical import bracket, sign
from flat_cutoff import line
from two_search import odd, decimal


def retained(P, K):
    # Every case in the classification in 02-flat.md, Section 1.
    if P == 3 and K >= (31 if K%2 else 24):
        return [(5, K)]
    if P == 4 and K >= 6:
        return [(5, k) for k in range(K, max(K, 7)+1)]
    if P == 5 and K >= 4:
        return [(5, k) for k in range(max(K, 5), max(K, 7)+1)]
    if P == 6 and 4 <= K <= 14:
        return [(6, K)]
    if P == 7 and K in (4, 6):
        return [(7, K)]
    return []


def before(P, K):
    return (P == 5 and (4 <= K <= 22 or K == 24)
            or P == 6 and 4 <= K <= 8
            or P == 7 and K in (4, 6))


def tail():
    # G=V_{5,K}(3(K+2)^2/2), scaled by 6(K+1)(2K+1)^2.
    # The identity has degree at most four on both sides.
    for k in range(4, 9):
        a, b = line(5, k)
        y = a-b*Q(3*(k+2)**2, 2)
        assert 6*(k+1)*(2*k+1)**2*(y-1) == 2*k**4+35*k**3+157*k**2+43*k-216
    assert 3*Q(11, 10)**3 < 4
    assert Q(5**2, 6) < Q(41, 20)**2
    assert Q(68, 25)**4*Q(10, 9) < 62
    m = 48
    assert Q(41, 10*m**2)+Q(123, 10*m**3)+Q(16, m**2)+Q(6*310, 41*m) < 1
    print('PASS exact tail constants and degree-four identity')


def activated(m, z):
    # Sign of m^3 z^(m-1)-C_{m-1}(1,z)^2, homogenized.
    a, b = z.numerator, z.denominator
    x, y = 1, b
    for _ in range(m-2):
        x, y = y, b*y+a*b*x
    v = m**3*(a*b)**(m-1)-y*y
    return (v > 0)-(v < 0)


def activation():
    from math import factorial
    from critical import decimal as fixed
    ell = sum(2*Q(1, n*3**n) for n in range(1, 8, 2))
    B = Q(153, 20)
    assert ell > Q(693, 1000) and Q(221, 20)*ell > B
    assert sum(B**i/factorial(i) for i in range(1, 22, 2)) > Q(21, 40)*256*B
    assert Q(51, 40)*(1-1/B) > 1 and Q(24, 23) < Q(21, 20)
    cut = Q(18136, 100000)
    assert Q(17, 40)**2 < cut
    n = 0
    for m in range(4, 256, 2):
        L, U = bracket(1, m, 6)
        assert sign(1, m, L) > 0 > sign(1, m, U)
        if m == 48:
            assert activated(m, cut*U) < 0
        else:
            assert activated(m, cut*L) > 0, m
        n += 1
    assert n == 126
    L, U = bracket(1, 48, 19)
    assert sign(1, 48, L) > 0 > sign(1, 48, U)
    digits = 15
    unit = 10**digits
    lo, hi = 0, unit
    while hi-lo > 1:
        c = (lo+hi)//2
        if activated(48, Q(c, unit)*U) < 0:
            lo = c
        else:
            hi = c
    assert activated(48, Q(lo, unit)*U) < 0 < activated(48, Q(hi, unit)*L)
    print('PASS activation maximum, m=4..254 even checked, tail from 256')
    print('P  j  strict ratio lower  strict ratio upper')
    print(1, 47, fixed(Q(lo, unit), digits), fixed(Q(hi, unit), digits))


def main():
    activation()
    tail()
    total = lines = earlier = 0
    print('P  K  j  W lower  W upper  first obstruction in the restricted family')
    for P in range(3, 8):
        for K in range(1, 46):
            tests = retained(P, K)
            if not tests:
                assert not before(P, K)
                continue
            total += 1
            lines += len(tests)
            j = K+1-K%2
            if j <= P:
                assert before(P, K)
                print(P, K, j, 'infinity infinity flat')
                earlier += 1
                continue
            L, U = bracket(P, j+1, 9)
            assert sign(P, j+1, L) > 0 > sign(P, j+1, U)
            below = []
            for p, k in tests:
                a, b = line(p, k)
                n = 2*k+p-3
                y = Q((k+1)*comb(n, 2*k+2), comb(n, 2*k)**2)
                assert a == k+1-y*comb(n, 2*k-2) and b == y*(k-2)*(2*k-3)
                if a-b*L < odd(U, P, j):
                    below.append(True)
                else:
                    assert a-b*U > odd(L, P, j), (P, K, p, k)
                    below.append(False)
            assert any(below) == before(P, K), (P, K, below)
            earlier += int(any(below))
            print(P, K, j, decimal(L), decimal(U), 'flat' if any(below) else 'long')
    print('PASS cutoffs, retained lines, earlier flat cutoffs', total, lines, earlier)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
