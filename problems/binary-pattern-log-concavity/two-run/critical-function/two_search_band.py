"""Exact estimates for 07-search-band.md, using only the standard library."""
from fractions import Fraction as Q
from math import factorial, comb, prod

from critical import critical
from two_search import odd
from two_search_growth import HALF, check_rectangles
from two_search_inner import root
from two_search_transport import saturation


def small_direct(p, n, A, B, low, hi):
    ell = p-2
    h0 = Q(1, n)
    x0 = Q(1, 4000)
    g = 1-p*saturation(p, (ell-1)*x0, x0)
    assert g > 0
    assert A*8*(1-3*x0)**(ell-1)*g**2*x0**(2-ell)/factorial(ell) >= 16*ell**2
    x1 = Q(ell, 3)
    assert Q(9, 5)*B*x1*x1 >= 16*ell**2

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
        theta = max(Q(9, 5), 4*(1+low)/(1+2*F+4*h))
        val = A*H+B*theta
        if val >= cost:
            return val/cost
        if X < ell*hmin:
            return (A*H+B/F)/cost
        t = F+h
        bottom = D*(1+low)
        r = e/(1+e)
        v = (ell+r)/(1-h)
        acc = Q(0)
        prod_lo = prod_hi = Q(1)
        for a in range(ell, 0, -1):
            z = X-(ell-a)*hmin
            u = ((1-h)*(ell-r)-(2+r)*z)/((z+(ell-r)*t)*(1+z))
            if u <= 0:
                return val/cost
            assert u*t < 1
            acc += u*prod_lo
            prod_lo *= 1-u*t
            prod_hi *= 1-u*bottom
        gain = max(0, acc-(2*v+t*v*v)*prod_hi)
        val = max(val, A*H+B*(1+low)*gain)
        return val/cost

    return check_rectangles(rect, x0, x1, Q(0), HALF)


def edges(p, n, A):
    delta = 1-Q(3, 2*(p-1)*(p-2))
    j = n-1
    t = 8*Q(n, j)**2/delta**2
    assert t*2*Q(n, j)**2/(1+Q(2, j)) <= A*n*p*p
    assert t*Q(3, 2)*(1+Q(2, j)+Q(1, 8)) <= A*n*p*p
    ell = p-2
    assert ell**2*(ell-1) <= A*comb(n+ell, ell-2)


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
        theta = Q(4) if p >= 26 else max(Q(9, 5), 2/(X+parts*h))
        factor = max(x, (1-Y-h)/(parts+1), x*(1-Y-h)/(X+parts*h))
        bound = a0*factor/(Y+h)+B*x*y*theta
        return bound/(C+(X+Y)/2)**2

    rows = []
    for gap, parts, C in [(3, 2, 2), (2, 3, Q(7, 4)), (8, 3, 2)]:
        rows.append(check_rectangles(rect, Q(0), Q(1), Q(0), Q(1)))
    return sum(v for v, _ in rows), min(t for _, t in rows)


def large(A, B):
    # Scale x by p-1.  Use only the first eleven terms.
    n, p0 = 17, 26
    A *= (p0-1)**2
    coeff = [HALF]+[Q(comb(p0, j+2), (p0-1)**(j+2)) for j in range(1, 11)]
    for j in range(11):
        coeff[j] *= prod(1-Q(r+1, n) for r in range(j))
    h = Q(1, 425)
    stop = Q(1, 12)
    assert 4*B*stop**2 >= 16
    assert A*sum(coeff[j]*h**(2-j)/factorial(j) for j in range(2, 11)) > 16

    def rectangle(x, X, _d, _D):
        H = sum(c/prod(X+i*h for i in range(j)) for j, c in enumerate(coeff))
        return x*x*(A*H+4*B)/16

    return check_rectangles(rectangle, h, stop, Q(0), Q(0))


def main():
    print('p N_min A B z0 reverse pieces & ratio (ppm) direct pieces & ratio (ppm)')
    for p in range(7, 27):
        n = 76 if p < 15 else 17
        start = 31657 if p < 15 else int(critical(p, 6)[1][0])
        A = Q(27, 5000) if p < 26 else Q(3, 1000)
        B = int(Q(7, 2000)*start) if p < 26 else 2429
        edges(p, n, A)
        r = reverse(p, n, A, B)
        if p == 26:
            d = large(A, B)
        else:
            if p == 7 or p >= 15:
                bands = [(Q(1, i), Q(1, i)) for i in range(1, 8)]
                bands.extend([(Q(1, 16), Q(1, 8)), (Q(0), Q(1, 16))])
            else:
                bands = [(Q(0), Q(1))]
            pieces = [small_direct(p, n, A, B, lo, hi) for lo, hi in bands]
            d = sum(v for v, _ in pieces), min(t for _, t in pieces)
        assert A*start+B < -odd(Q(start), 7, 7)
        print(p, n, A, B, start, *r, *d, flush=True)
    print('PASS all bounds against O_7(7,z)')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
