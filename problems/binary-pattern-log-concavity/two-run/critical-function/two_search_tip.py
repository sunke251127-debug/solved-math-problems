"""All scores K>=36, actual p=1,2,3.  Companion to 07-search-tip.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path

import two_search as S
from finite import CASES


START = 49
UPPER = Q(203, 200)
LOWER = Q(49, 50)


def falling(x, i):
    return prod(x-j for j in range(i))


def margins(h):
    s, t = 2*h+3, 203*(2*h+2)
    for E, u, v in ((37, h+s, 0), (h, 2*h+s, 0),
                    (2*h, 4*h+s, 0), (4*h, s, s*(h+1)**2)):
        H = E+s
        den = t**5*falling(H, 5)
        num = sum(comb(h+1+i, 2*i+1)*falling(E, i)*200**i*t**(5-i)
                  *falling(H-i, 5-i) for i in range(6))
        yield 600*num**2-(3*t*u+200*v)*den**2


def bounds():
    lengths = []
    for row in zip(*(margins(h) for h in range(START, START+34))):
        assert row[0] > 0
        j = 0
        while any(row):
            assert row[0] >= 0 and len(row) > 1
            row = [a-b for a, b in zip(row[1:], row)]
            j += 1
        lengths.append(j)
    print('PASS four length estimates', *lengths)
    m = 102
    assert Q(120**2, m**4)*Q(407, 100)**5*Q(101, 100) < Q(16, 100)
    assert Q(m, m+1)*Q(84, 100) > Q(1, 2)
    assert Q(12, m+1) < Q(1, 8)
    for y, a in [(Q(5), 20000), (Q(59, 20), 350)]:
        assert sum((2*y)**i/factorial(i) for i in range(25)) > a
        assert Q(4)/(1-Q(1, a))**2 < Q(403, 100)
        assert Q(a+1, a-1) < Q(1007, 1000)
        assert 4*Q(17, 16)*Q(403, 100)*Q(1007, 1000) < 18
        if y == 5:
            assert 18*y*(7*y+3) < a
        else:
            assert 18*y*6 < a
    print('PASS odd targets and derivative constants')


def support(h, par, mode, e, rescale):
    eps, sh, d = CASES[mode]
    r = 2*h+par
    k = r-sh
    s = k+d
    N = s+(r-eps+1)//2+e
    L = e+3

    def part(i):
        coeff = [0]*(L+3)
        for mark in range(eps+1):
            u, nu = divmod(r+i-mark, 2)
            a = N-s-i-u-nu
            for v in range(min(a, u)+1):
                j = L+u-h-v
                assert 0 <= j < len(coeff)
                t = comb(u+nu+v, 2*v+nu)*comb(s+i+a-v, a-v)
                coeff[j] += t*k**j if rescale else t
        return S.Poly(coeff)

    return k, *[part(i) for i in (-1, 0, 1)]


def direct(par, mode, e):
    c = LOWER if par == 1 and mode <= 1 and e in (3, 4, 5) else UPPER
    samples = []
    length = 2*e+11
    for h in range(START, START+4*e+18):
        k, a, b, u = support(h, par, mode, e, True)
        f = k*b*b-(k+1)*a*u
        assert len(f) <= length
        samples.append(S.scaled(f, c.numerator, c.denominator)*
                       c.denominator**(length-len(f)))
    for i, v in enumerate(S.diffs(samples)):
        if i == len(samples)-1:
            assert not v
        prefix = 0
        for u in v:
            prefix += u
            assert prefix >= 0, (par, mode, e, i)
        if not i:
            assert prefix > 0
    return len(samples)


def near(h):
    def g(h, e=3, mode=0):
        k, a, b, c = support(h, 1, mode, e, False)
        return (k+1)*(b*b-a*c), b*b

    def shift(f, k):
        assert len(f) <= 32
        return S.scaled(f, k, 100)(S.Poly([98, 1]))*100**(32-len(f))

    k, a, b, c = support(h, 1, 0, 3, False)
    t = (a.derivative()*c+a*c.derivative())*b-2*a*c*b.derivative()
    yield shift(8*(k+1)*t-b**3, k)
    l, u = g(h)
    for j, e, mode in [(h, 3, 1), (h, 4, 0), (h, 4, 1),
                       (h, 5, 0), (h, 5, 1), (h+1, 3, 0)]:
        r, v = g(j, e, mode)
        yield shift(r*u-l*v, 2*j+1)
    f = u-2*l
    assert len(f) <= 32
    yield S.Poly([S.scaled(f, 203*(k-1), 200)(1)*200**(32-len(f))])


def comparisons():
    for i, row in enumerate(zip(*(near(h) for h in range(START, START+82)))):
        assert row[0][0] > 0
        for v in S.diffs(list(row)):
            assert not v or min(v) >= 0
        assert not v
    assert i == 7
    print('PASS derivative, six comparisons, endpoint test')
    print('p=1 support distance and number of Newton positions')
    total = 0
    for e in range(1, 38):
        positions = sum(direct(par, mode, e) for par in (1, 2) for mode in range(4))
        print(e, positions, flush=True)
        total += positions
    print('PASS low support distances', total)



def endpoints():
    S.RANGES[1] = (36, 99, 354, 99)
    old_cap = Q(0)
    print('j n lower upper')
    for j in range(37, 352, 2):
        S.LENGTHS[j] = 3*((j+1)//2)+(4 if j <= 69 else 3)
        low, high, length = S.contact(1, j)
        assert old_cap < low < high < UPPER*(j-1)
        old_cap = high
        if j == 99:
            assert high < LOWER*101
        if j >= 101:
            assert LOWER*j < low
        print(j, length, S.decimal(low), S.decimal(high), flush=True)
    print('PASS all root brackets')


def finite():
    print('p direction individual Newton distinguished extra-targets')
    for i in range(4):
        print(*S.worker((1, i)), flush=True)
    print('PASS scores from 36 to 99')


def at354():
    assert 348*UPPER < 354
    for k in (349, 351):
        _, a, b, c = support((k-1)//2, 1, 0, 3, False)
        z = 354
        G = (k+1)*(1-Q(int(a(z)*c(z)), int(b(z)**2)))
        assert G < Q(1, 2) < min(Q(k, k+1), S.odd(Q(z), 1, k))
    print('PASS all cutoffs through 351')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--part', choices=('all', 'large', 'finite', 'roots'), default='all')
    args = parser.parse_args()
    assert CASES == [(0, 0, 1), (0, 0, 0), (1, 0, 0), (1, 1, 0)]
    bounds()
    S.init(str(args.flint_dir.resolve()) if args.flint_dir else None)
    if args.part in ('all', 'large'):
        comparisons()
        at354()
    if args.part != 'large':
        endpoints()
        if args.part != 'roots':
            finite()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
