"""Short arithmetic checks for 07-search-score.md, using the standard library."""
from fractions import Fraction as Q
from math import comb, isqrt

from finite import diff, row
from two_search_transport import saturation


def reverse_chart(r, e):
    # For s<=6 only r=6,7 at i=2 needs a new check.
    pieces = tests = 0
    for s in range(r-1, 7):
        deg = 2*(r+s)-8

        def at(t, p):
            a, b, c = row(r, s, M*p+t, p, e)[1:4]
            return b*b-2*a*c

        for M in range(1, r+1):
            if M < r:
                for t in (0, 1):
                    ds = diff([at(t, 2+v) for v in range(deg+1)])
                    assert min(ds) >= 0
                    tests += len(ds)
                    pieces += 1
                grid = [diff([at(2+u, 3+u+v) for v in range(deg+1-u)]) for u in range(deg+1)]
            else:
                grid = [diff([at(u, 2+v) for v in range(deg+1-u)]) for u in range(deg+1)]
            for v in range(deg+1):
                ds = diff([line[v] for line in grid[:deg+1-v]])
                assert min(ds) >= 0
                tests += len(ds)
            pieces += 1
    return pieces, tests


def constants():
    out = [reverse_chart(r, e) for r in (6, 7) for e in (0, 1)]
    print('PASS reverse small-s charts', *(sum(t) for t in zip(*out)))
    # Positive supports, reverse orientation.
    assert 9*(3+Q(2, 17))**2 < 90
    assert 90*3*4*Q(15, 13)/4 < 312
    print('PASS reverse orientation, sqrt coefficient', 312+360)
    # Positive supports, forward orientation.
    print('p  minimum K  degree  threshold divisor  total nonlinear coefficient (ceil)')
    for p, K, a, L in ((5, 76, 3, 28), (6, 76, 4, 40), (15, 17, 4, 40)):
        C = Q(16*(p-1)**a*p**2*(6 if a == 3 else 24), comb(p, a+2))/(1-Q(a, K))**a
        total = C/L**(a-2)+4*L**2+672
        assert total < 16384
        print(p, K, a, L, -(-total//1))
    # The two support edges.
    assert 8*Q(17, 16)**2*(2+Q(5, 16))*Q(7, 5)*Q(5, 4)**2 < 64
    for ell, K in ((4, 76), (13, 17)):
        assert (ell+2)**2*K*ell**2*(ell-1) < 64*comb(K+ell, ell-2)
    print('p=5, interval for t, left-edge constant (ceil, thousandths)')
    points = [Q(0), Q(1, 2), Q(7, 10), Q(4, 5), Q(9, 10), Q(1)]
    for lo, hi in zip(points, points[1:]):
        c = 1-5*saturation(5, Q(3, 2)*(1-lo+Q(2, 76)), Q(1, 76))
        assert 0 < c <= 1
        A, B = 1-Q(3, 76), 1-c*Q(1, 76)
        if c*hi*hi <= A*B:
            denom = A*B/hi+B+A*c+c*hi
        else:
            root = Q(isqrt(10**18*A*B*c//1), 10**9)
            denom = B+A*c+2*root
        v = 900/denom**2
        assert v < 64
        print(lo, hi, -(-1000*v//1))
    print('PASS both edges')
    assert 4*(1-Q(1, 4*10**10))**2-Q(1, 10**10) > Q(399, 100)
    assert Q(16384, 10**5)+Q(64, 17) < Q(399, 100)
    assert Q(200, 64) < Q(399, 100)
    print('PASS high-weight rectangle')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    constants()
