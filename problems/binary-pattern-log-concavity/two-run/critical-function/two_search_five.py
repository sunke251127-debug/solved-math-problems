"""All-axis comparison for actual p=5. See 07-search-five.md."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil, factorial, prod
from pathlib import Path

import two_search as S
import two_search_low as L
import two_search_more as M
import two_search_seven as V
from two_search_growth import check_rectangles, HALF
from two_search_inner import root
from two_search_six import reverse
from two_search_transport import saturation

P, N_MIN, CAP = 5, 122, 5700
A, B = Q(21, 1000), 60
MARKED, DONOR = Q(36, 1000), Q(17, 1000)
SPLIT = Q(3, 40)


def small_direct(p, n, A, B, low, hi, w=1, lower_x=None, upper_x=Q(4)):
    ell = p-2
    h0 = Q(1, n)
    x0 = Q(1, 12000)
    g = 1-p*saturation(p, (ell-1)*x0, x0)
    assert g > 0
    assert A*8*(1-3*x0)**(ell-1)*g**2*x0**(2-ell)/factorial(ell) >= 16*ell**2
    # Large x when d=1, and d>=2
    assert 16*(ell-1)**2*h0*(1+(ell-1)*h0)**2 < (2-2*h0)*2*(1-2*h0)*4/(4+h0)*Q(4, 5)
    assert 16*B >= 16*ell**2

    def rect(x, X, D, F):
        e = hi
        if low:
            if D*low > min(h0, X):
                return None
            F = min(F, h0/low, X/low)
        if D:
            e = min(e, h0/D, X/D)
        h = min(X, F*e, h0)
        hmin = low*D
        den = prod(X+i*h for i in range(ell))
        g0 = 1-p*saturation(p, X+(ell-2)*h, h)
        assert g0 > 0
        H = (8*root((1+x-3*h)**3*(1-2*h)*g0**3)*(1+2*x/(2+x))*
             (1+x-3*h)**(ell-3)*prod(1+j*hmin/(2+X) for j in range(ell))/den)

        # E bound and diagonal loss
        y = X+(ell-w*low)*F
        rate = (1-2*D)/(1-D)
        C2 = 16*rate
        g = 1-p*saturation(p, y, h)
        assert g > 0
        dl = (ell-w*e)*D/X
        dh = (ell-w*low)*F/x
        if dh <= 1:
            umin = max(0, x-(p-1)*h)
            cmax = max(t/(1-h+t*g)*(y/(1-h+y+max(0, t-Q(1, 4)-h)*g))**(p-2)
                       for t in (Q(1, 4), HALF, Q(3, 4), Q(1)))
            C2 = min(C2, rate*(2+2*p*(p-1)*cmax*y*(2/(2+umin))**2/(1-h))**2)
        C = max((2-2*D)/(1+g), (2-2*D-h)/(1-h+g))
        R = rate*C*C/(1-(X/(1-h+X))**p)
        R *= 1-dl/(1+dl)*hmin/(X+hmin)
        if dl:
            num = max(0, R+(R-1)/(dl if R >= 1 else dh)+1/(1+dl))
            if num == 0 or R == 0:
                return Q(100)
            C2 = min(C2, num*num/R)
        T = min(R*(1+dh)**2, (1+4*dh)**2)
        if T <= 1:
            return Q(100)

        # (1-P_i P_j)/D^2.  Factor out h and use h/D^2 >= low/F.
        def gap(a):
            g = 2*(1-2*h)/((a+h)*(a+1))
            return g*(2-min(1, 2*h/((x+h)*(1+x))))

        g1, g2 = gap(X), gap(X+ell*F+h)
        loss = g1+max(0, 1-h*g1)*g2
        cost = C2*(ell-w*low)**2/(x*x)-loss*low/(F*T)
        if cost <= 0:
            return Q(100)
        n1 = (1-e)**2
        val = A*H+B*4*n1/(1-2*D+4*h)
        if val >= cost or e == 1:
            return val/cost

        def shift(inner):
            t = F*(1-low) if inner else F
            bottom = D*(1-e) if inner else D
            r = e/(1-e) if inner else e
            v = (ell+r)/(1-h)
            acc = Q(0)
            prod_lo = prod_hi = Q(1)
            for a in range(ell, 0, -1):
                z = X+a*h
                u = ((1-h)*(ell-r)-(2+r)*z)/((z+(ell-r)*t)*(1+z))
                if u <= 0:
                    return Q(0), Q(1)
                assert u*t < 1
                acc += u*prod_lo
                prod_lo *= 1-u*t
                prod_hi *= 1-u*bottom
            gain = max(0, acc-(2*v+t*v*v)*prod_hi)
            return gain, 1-bottom*gain

        Li, Qi = shift(True)
        Lc, _ = shift(False)
        val = max(val, A*H+B*n1*Li/Qi)
        # The shift with t=D gives alpha >= 1 + j*Lc/N.
        val0 = A*H*(1-h*Lc)+B*n1*Li/Qi
        add2 = 4*n1*A*H*Lc*B/Qi
        val = max(val, val0+root(add2))
        return val/cost

    return check_rectangles(rect, lower_x or x0, upper_x, Q(0), HALF)


def estimates():
    n = N_MIN
    assert 64 <= A*n*P**2
    assert A*CAP+B < -S.odd(Q(CAP), P, 3)
    m = n//2
    assert m >= 25
    rate = Q(4, P**2*(2*m+1))/Q(7, 8)**2
    assert rate < -S.odd(Q(1630), P, 3)/1630
    print('PASS both sides of Z, moderate-weight rate', rate)

    h = Q(1, n)
    assert SPLIT+h < Q(1, 10)
    assert Q(2, 5)*(1-h)/(SPLIT+3*h)*(A-DONOR) >= MARKED-A
    assert Q(97, 100)**2 < 1-3*h
    assert Q(97, 100)**4*Q(5, 4)**4*A >= MARKED
    assert DONOR*(1+(1-h)/(Q(1, 10)+2*h))**3 >= A*P*P
    print('PASS mark transfer')
    print('reverse pieces & ratio (ppm)', *reverse(P, n, A, B))
    print('lo hi A w direct pieces & ratio (ppm)')
    for i in (1, 2):
        t = Q(1, i)
        for a, w, x0, x1 in ((MARKED, 1, None, SPLIT), (A, 1, SPLIT, Q(4)),
                              (DONOR, 2, None, Q(1, 10))):
            print(t, t, a, w, *small_direct(P, n, a, B, t, t, w, x0, x1), flush=True)
    bands = [(Q(1, i), Q(1, i)) for i in range(3, 8)]
    bands.extend([(Q(1, 16), Q(1, 8)), (Q(1, 40), Q(1, 16)), (Q(0), Q(1, 40))])
    for lo, hi in bands:
        print(lo, hi, A, 1, *small_direct(P, n, A, B, lo, hi), flush=True)
    print('PASS all direct estimates')

HOST, SMALL, SMOOTH = 92, 100, 116
SIZES = [*range(1, 31), 36, 44, 54]


def blocks():
    assert HOST < SMALL < 2*HOST
    bound = {a: 0 for a in SIZES}
    for r0 in range(1, HOST):
        m = HOST+r0
        if m < SMALL:
            m += HOST
        assert m-HOST < SMALL <= m
        r = r0
        while r:
            a = max(v for v in SIZES if v <= r)
            q = sum(i*i for i in range(r-a+1, r+1))
            cap = ceil(Q(10*CAP*q, 2*a*(m+1)**2))
            bound[a] = max(bound[a], cap)
            r -= a
    bound[HOST] = 2*CAP
    print('cap p m ordinary')
    for a, cap in bound.items():
        assert cap
        V.CAP = cap
        print(cap, *V.lc_block((P, a)), flush=True)
    print('PASS all block sizes')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--part', choices=('all', 'estimates', 'fixed', 'short', 'blocks'),
                        default='all')
    args = parser.parse_args()
    if args.part in ('all', 'estimates'):
        estimates()
    if args.part in ('all', 'fixed', 'short'):
        S.init(str(args.flint_dir.resolve()) if args.flint_dir else None)
    if args.part in ('all', 'fixed'):
        print('p last_k groups individual Newton')
        print(*L.fixed((P, N_MIN-2)), flush=True)
    if args.part in ('all', 'short'):
        assert SMOOTH <= N_MIN-4
        print('PASS short rows', M.lc_short(P, CAP, SMALL, SMOOTH), flush=True)
    if args.part in ('all', 'blocks'):
        blocks()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
