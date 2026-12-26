"""E(6,1), E(6,2), E(6,3). See 07-search-six.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

import two_search as S
import two_search_low as L
import two_search_more as M
import two_search_seven as V
from two_search_band import edges
from two_search_growth import HALF, check_rectangles
from two_search_inner import small_direct


def reverse(p, n, A, B):
    h0 = Q(1, n)
    H = p*p*(1-Q(3*(n-1), (p*p-1)*(n-2)))
    assert A*H*(n-2) >= 16
    assert A*H*(n-3) >= Q(72, 5)
    a0 = A*H/2

    def rect(x, X, y, Y):
        if X < y:
            return None
        Y = min(Y, X)
        x = max(x, y)
        h = min(h0, Y, (X-y)/gap)
        e = min(HALF, 2*h/(x-Y)) if x > Y else HALF
        theta = (1-e)**2*max(4, 2/(Y+2*h))
        factor = max(x, (1-Y-h)/(parts+1), x*(1-Y-h)/(X+parts*h))
        bound = a0*factor/(Y+h)+B*x*y*theta
        return bound/(C+(X+Y)/2)**2

    rows = []
    for gap, parts, C in [(3, 2, 2), (2, 3, Q(7, 4)), (8, 3, 2)]:
        rows.append(check_rectangles(rect, Q(0), Q(1), Q(0), Q(1)))
    return sum(v for v, _ in rows), min(t for _, t in rows)


P, N_MIN, BLOCK, CAP = 6, 100, 32, 6800


def estimates():
    p, n, A, B = P, N_MIN, Q(3, 250), 65
    assert A*CAP+B < -S.odd(Q(CAP), p, 3)
    edges(p, n, A)
    r = reverse(p, n, A, B)
    bands = [(Q(1, i), Q(1, i)) for i in range(1, 8)]
    bands.extend([(Q(1, 16), Q(1, 8)), (Q(1, 40), Q(1, 16)), (Q(0), Q(1, 40))])
    pieces = [small_direct(p, n, A, B, lo, hi) for lo, hi in bands]
    d = sum(v for v, _ in pieces), min(t for _, t in pieces)
    print('p N_min A B Z reverse pieces & ratio (ppm) direct pieces & ratio (ppm)')
    print(p, n, A, B, CAP, *r, *d)
    m = n//2
    assert m >= 25
    delta = 1-Q(3, 2*(p-1)*(p-2))
    rate = Q(4, p*p*(2*m+1))/delta**2
    assert rate < -S.odd(Q(2670), p, 3)/2670
    print('PASS both sides of Z, moderate-weight rate', rate, flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--part', choices=('all', 'estimates', 'fixed', 'blocks'),
                        default='all')
    args = parser.parse_args()
    if args.part in ('all', 'estimates'):
        estimates()
    if args.part in ('all', 'fixed'):
        S.init(str(args.flint_dir.resolve()) if args.flint_dir else None)
        print('p last_k groups individual Newton')
        print(*L.fixed((P, N_MIN-2)))
        print('PASS short rows', M.lc_short(P, CAP, BLOCK, N_MIN-4), flush=True)
    if args.part in ('all', 'blocks'):
        V.CAP = CAP
        print('p m ordinary')
        for m in range(BLOCK, 2*BLOCK):
            print(*V.lc_block((P, m)), flush=True)
        print('PASS all ordinary blocks')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
