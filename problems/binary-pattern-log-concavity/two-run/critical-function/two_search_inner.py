"""Exact bounds for 07-search-inner.md.  Python standard library only."""
from fractions import Fraction as Q
from math import prod, isqrt, factorial, comb
from two_search_growth import check_rectangles, HALF
from two_search_transport import saturation
from two_search_third import reverse as prev_reverse, direct as prev_direct


def root(z):
    return Q(isqrt(z*10**16//1), 10**8)


def small_direct(p, n, A, B, low, hi):
    ell = p-2
    h0 = Q(1, n)
    x0 = Q(1, 4000)
    g = 1-p*saturation(p, (ell-1)*x0, x0)
    assert g > 0
    assert A*8*(1-3*x0)**(ell-1)*g**2*x0**(2-ell)/factorial(ell) >= 16*ell**2
    # Large x when d=1, and d>=2
    assert h0 > 0
    assert 5*(4+h0)*(ell-1)**2*h0*(1+(ell-1)*h0)**2 < (1-h0)*(1-2*h0)*4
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
        y = X+(ell-low)*F
        rate = (1-2*D)/(1-D)
        C2 = 16*rate
        g = 1-p*saturation(p, y, h)
        assert g > 0
        dl = (ell-e)*D/X
        dh = (ell-low)*F/x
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
        cost = C2*(ell-low)**2/(x*x)-loss*low/(F*T)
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

    return check_rectangles(rect, x0, Q(4), Q(0), HALF)


def small_reverse(p, n, A, B):
    h0 = Q(1, n)
    a0 = A*Q(13*p*p, 30)

    def rect(x, X, y, Y):
        if X < y:
            return None
        Y = min(Y, X)
        x = max(x, y)
        h = min(h0, Y, (X-y)/2)
        e = min(HALF, 2*h/(x-Y)) if x > Y else HALF
        theta = (1-e)**2*max(4, 2/(Y+2*h))
        factor = max(x, (1-Y-h)/4, x*(1-Y-h)/(X+3*h))
        bound = a0*factor/(Y+h) + B*x*y*theta
        return bound/(2+(X+Y)/2)**2

    return check_rectangles(rect, Q(0), Q(1), Q(0), Q(1))


def large(A, B):
    # Scale x by p-1.  Use only the first seven terms.
    n, p0 = 17, 19
    A *= (p0-1)**2
    coeff = [HALF]+[Q(comb(p0, j+2), (p0-1)**(j+2)) for j in range(1, 7)]
    for j in range(7):
        coeff[j] *= prod(1-Q(r+1, n) for r in range(j))
    h = Q(1, 238)
    stop = Q(1, 12)
    assert 4*B*stop**2 >= 16
    assert A*sum(coeff[j]*h**(2-j)/factorial(j) for j in range(2, 7)) > 16

    def rectangle(x, X, _d, _D):
        H = sum(c/prod(X+i*h for i in range(j)) for j, c in enumerate(coeff))
        return x*x*(A*H+4*B)/16

    return check_rectangles(rectangle, h, stop, Q(0), Q(0))


def main():
    print('p  N_min  A  B  reverse pieces & ratio (ppm)  direct pieces & ratio (ppm)')
    for p in range(5, 20):
        n = 76 if p < 15 else 17
        A, B, start = {5:(Q(13, 250), 50, 1630), 6:(Q(1, 40), 65, 2670)}.get(
            p, (Q(7, 200), 1500, 31657))
        assert 64 <= A*n*p*p
        if p < 7:
            assert A*(n-4)*Q(13*p*p, 180) > 4
            r = small_reverse(p, n, A, B)
            bands = [(Q(1, i), Q(1, i)) for i in range(1, 8)]
            bands.extend([(Q(1, 16), Q(1, 8)), (Q(1, 40), Q(1, 16)), (Q(0), Q(1, 40))])
            pieces = [small_direct(p, n, A, B, lo, hi) for lo, hi in bands]
            d = sum(v for v, _ in pieces), min(t for _, t in pieces)
        else:
            r = prev_reverse(p, n, A, B)
            d = prev_direct(p, n, A, B, Q(0), Q(1)) if p < 19 else large(A, B)
        print(p,n,A,B,*r,*d,flush=True)
        assert A*start+B < Q(start, 12)-Q(2, 3)
        assert A*start+B < Q(4, 5)*(Q(4*start**3, (27+6*start)**2)-1)
    print('PASS inward shifts and global bounds')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
