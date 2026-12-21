"""Rational bounds and independent tests for 07-search-transport.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, prod
from functools import lru_cache

from finite import row, CASES


def saturation(p, y, h):
    u = y/(1-h+y)
    return u**(p-1)/sum(u**i for i in range(p))


def slope_bounds(p, upper):
    # delta <= 1/8, seven bands from 1/8 to infinity
    h = Q(1, 76)
    Y = upper*Q(9, 8)
    u = Y/(1-h+Y)
    yield min(Q(4), 2+2*p*(p-1)*u**(p-2)*Y/(1-h))
    for i in range(7):
        t = Q(2**i, 8)
        Y = upper+(min(2*t*upper, Q(p-1, 2)) if i < 6 else Q(p-1, 2))
        G = 1/((1-(upper/(1-h+upper))**p)*(1-Q(p, 2)*saturation(p, Y, h)))
        assert G >= 1
        yield min(Q(4), G+(G-1/G)/t+1/((1+t)*G))


def small_ratio(p, lo, hi):
    h = Q(1, 76)
    ell = p-2
    g = 1-p*saturation(p, hi+(ell-2)*h, h)
    assert 0 < g <= 1
    extra = 8*(1-3*h)**2*g**2*(1+2*lo/(2+lo))*(1+lo-3*h)**(ell-3)
    if lo == 0:
        assert hi == h
        extra *= hi**(2-ell)/prod(range(1, ell+1))
    else:
        extra *= lo**2/prod(hi+j*h for j in range(ell))
    bounds = list(slope_bounds(p, hi))
    return (extra+2000*lo**2)/((p-1)*max(bounds))**2


def vandermonde_terms(p, n, lo, hi, start, end, large=False):
    h = Q(1, n)
    m = h/(p-1) if large else h
    if lo == 0:
        assert hi == m and start >= 2
    for i in range(start, end+1):
        a = Q(comb(p, i+2))
        if large:
            a = a/(p-1)**(i+2) if i else Q(1, 2)
        a *= prod(1-(j+1)*h for j in range(i))
        if lo == 0:
            yield a*hi**(2-i)/prod(range(1, i+1))
        else:
            yield a*lo**2/prod(hi+j*m for j in range(i))


def medium_ratio(p, lo, hi):
    extra = sum(vandermonde_terms(p, 76, lo, hi, 2 if not lo else 0, 4))
    return (extra+40000*lo**2)/(16*(p-1)**2)


def large_ratio(p, lo, hi):
    extra = sum(vandermonde_terms(15, 17, lo, hi, 2 if not lo else 0, 4, True))
    return extra*Q(25, 2)


def certify(p, ratio, first, last):
    # For all intervals the numerator is bounded from below and the
    # denominator from above over the whole closed interval.
    stack = [(Q(0), first), (first, last)]
    lower = Q(10**6)
    count = 0
    while stack:
        lo, hi = stack.pop()
        v = ratio(p, lo, hi)
        if v < 1:
            assert lo and hi-lo > Q(1, 10**6), (p, ratio.__name__, lo, hi, v)
            mid = (lo+hi)/2
            stack.extend(((lo, mid), (mid, hi)))
        else:
            count += 1
            lower = min(lower, v)
    return count, int(10**6*lower)


def constants():
    print('p  subintervals  lower ratio (floor, ppm)')
    for p in (5, 6):
        assert 2000*Q(1, 2)**2 >= 16*(p-1)**2
        print(p, *certify(p, small_ratio, Q(1, 76), Q(1, 2)))
    for p in range(7, 15):
        print(p, *certify(p, medium_ratio, Q(1, 76), Q(p-1, 50)))
    print('>=15', *certify(15, large_ratio, Q(1, 238), Q(2, 5)))
    # Reverse orientation and both support edges.
    assert 9*(4+4*Q(18, 17)) < 75
    assert Q(65, 6)-9 > Q(75**2, 4000)
    assert Q(200*13, 30) > 84
    assert Q(17, 8)*2*Q(7, 5)**2 < 9
    assert 1+Q(4, 16)+Q(4*9, 16**2) < Q(7, 5)
    for ell in range(3, 13):
        assert ell**2*(ell-1) < comb(76+ell, ell-2)
    ell = 13
    assert ell**2*(ell-1)*(ell+1)**2 < 200*comb(17+ell, ell-2)
    assert Q(4, 3)*1630-Q(2, 3) > 1630+500
    assert Q(4, 3)*31657-Q(2, 3) > 31657+10000
    assert Q(4, 3)-Q(2, 3*1630) > Q(200, 14**2)
    print('PASS rational estimates and support edges', flush=True)

@lru_cache(None)
def coeffs(r, s, N, p):
    a = row(r, s, N, p, 0)
    return a+[0]*(s+5-len(a))


def samples():
    print('p  equal-indices  direct  reverse  left-edge  right-edge')
    for p in (5, 6, 7, 10, 14, 15, 20, 48):
        if p < 15:
            den, num, B, k0 = 1, 1, 2000 if p <= 6 else 40000, 75
        else:
            den, num, B, k0 = (p-1)**2, 200, 0, 16
        counts = [0]*5
        for k in (k0, k0+1):
            K = k+1
            for eps, sh, shift in CASES:
                r, s = k+sh, k+shift
                lengths = {r+s+(p-2)*i+x for i in {1, 2, k//4, (k+1)//2}
                           for x in range(-3, 5)}
                lengths.update([r+s+K//10, r+s+K//3, p*K, 3*p*K])
                for N in sorted(lengths):
                    parts = [(coeffs(r-e-1, s-1, N, p), coeffs(r-e, s, N, p),
                              coeffs(r-e+1, s+1, N, p)) for e in range(eps+1)]
                    for a, b, c in parts:
                        for u, v, w in parts:
                            for i in range(r//2+2):
                                assert a[i]*w[i] <= b[i]*v[i]
                                counts[0] += 1
                                if not a[i] and not c[i]:
                                    continue
                                for j in range(i):
                                    x, y, t = a[i]*w[j], c[i]*u[j], b[i]*v[j]
                                    if x+y <= 2*t:
                                        continue
                                    if not b[i]:
                                        counts[3 if x else 4] += 1
                                    else:
                                        counts[1 if x > t else 2] += 1
                                    assert ((x+y-2*t)*K*K*i*den <= (i-j)**2*v[j]*
                                            (K*num*b[i-1]+B*i*den*b[i]))
                    coeffs.cache_clear()
        print(p, *counts, flush=True)
    print('PASS marked and unmarked spot checks')


def cutoff(P, K):
    """First p>=max(P,15) with -O_j(P,70p^2)>14000(p/(p-1))^2."""
    if P < 1 or K < 1:
        raise ValueError('P and K must be positive')
    j = K+1-K%2

    def succeeds(p):
        z = 70*p*p
        a, b = 1, P
        for _ in range(j-1):
            a, b = b, P*b+z*a
        return ((j+1)*((j+1)*z**j-b*b)*(p-1)**2 >
                14000*p*p*(j+2)*b*b)

    lo = max(P, 15)-1
    hi = lo+1
    while not succeeds(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        q = (lo+hi)//2
        if succeeds(q):
            hi = q
        else:
            lo = q
    assert succeeds(hi) and (hi == max(P, 15) or not succeeds(hi-1))
    return hi


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cutoff', type=int, nargs=2, metavar=('P', 'K'))
    args = parser.parse_args()
    if args.cutoff is not None:
        print(cutoff(*args.cutoff))
    else:
        constants()
        samples()
