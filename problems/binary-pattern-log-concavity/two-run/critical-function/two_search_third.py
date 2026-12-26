"""Rational bounds for 07-search-third.md, using only the standard library."""
from fractions import Fraction as Q
from math import factorial, comb, prod

from two_search_growth import HALF, check_rectangles
from two_search_transport import saturation


def reverse(p, n, A, B):
    h0 = Q(1, n)
    a0 = A*Q(13*p*p, 30)

    def rect(x, X, y, Y):
        if X < y:
            return None
        Y = min(Y, X)
        x = max(y, x)
        h = min(h0, Y)
        factor = max(x, (1-Y-h)/4, x*(1-Y-h)/(X+3*h))
        bound = a0*factor/(Y+h)+B*x*y*Q(9, 5)
        return bound/(2*(1+X+Y))**2

    return check_rectangles(rect, Q(0), Q(1), Q(0), Q(1))


def direct(p, n, A, B, low, hi):
    # low <= 1/d <= hi, with d=i-j.
    ell = p-2
    h0 = Q(1, n)
    x1 = Q(ell, 3)
    x0 = Q(1, 2000)
    g = 1-p*saturation(p, (ell-1)*x0, x0)
    assert g > 0
    assert A*8*(1-3*x0)**(ell-1)*g**2*x0**(2-ell)/factorial(ell) >= 16*ell**2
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
        y = X+(ell-low)*F
        g0 = 1-p*saturation(p, X+(ell-2)*h, h)
        assert g0 > 0
        H = (8*(1-3*h)**2*g0**2*(1+2*x/(2+x))*(1+x-3*h)**(ell-3)
             /prod(X+i*h for i in range(ell)))
        # Lower bounds for theta by complete-row adjacent ratios.
        theta = max(Q(9, 5), 4*(1+low)/(1+2*F+4*h))
        t = F+h
        r = e/(1+e)
        u = max(0, ((1-h)*(ell-r)-(2+r)*X)/((X+ell*t)*(1+X)))
        v = (ell+r)/(1-h)
        assert u*t < 1
        j = D*(1+low)
        drift = u*sum((1-u*t)**i for i in range(ell))-(2*v+t*v*v)*(1-u*j)**ell
        theta = max(theta, (1+low)*drift)
        rate = (1-2*D)/(1-D)
        C2 = 16*rate
        if (ell-low)*F <= x:
            v = y/(1-h+y)
            C2 = min(C2, rate*(2+2*p*(p-1)*v**(p-2)*y/(1-h))**2)
        if D:
            a = p*saturation(p, y, h)
            C = max((2-2*D)/(2-a), (2-2*D-h)/(2-h-a))
            R = rate*C*C/(1-(X/(1-h+X))**p)
            dl = (ell-e)*D/X
            dh = (ell-low)*F/x
            B1 = max(0, R+(R-1)/(dl if R >= 1 else dh)+1/(1+dl))
            if B1 == 0 or R == 0:
                # T <= 0. Cap the infinite ratio for the printed minimum.
                return Q(100)
            C2 = min(C2, B1*B1/R)
        return (A*H+B*theta)*x*x/((ell-low)**2*C2)

    return check_rectangles(rect, x0, x1, Q(0), HALF)


def large(A, B):
    # Scale x by p-1.  Use only the first seven terms.
    n, p0 = 17, 15
    A *= (p0-1)**2
    coeff = [HALF]+[Q(comb(p0, j+2), (p0-1)**(j+2)) for j in range(1, 7)]
    for j in range(7):
        coeff[j] *= prod(1-Q(r+1, n) for r in range(j))
    h = Q(1, 238)
    stop = Q(1, 16)
    assert 4*B*stop**2 >= 16
    assert A*sum(coeff[j]*h**(2-j)/factorial(j) for j in range(2, 7)) > 16

    def rectangle(x, X, _d, _D):
        H = sum(c/prod(X+i*h for i in range(j)) for j, c in enumerate(coeff))
        return x*x*(A*H+4*B)/16

    return check_rectangles(rectangle, h, stop, Q(0), Q(0))


def main():
    print('p  N_min  A  B  reverse pieces & ratio (ppm)  direct pieces & ratio (ppm)')
    for p in range(5, 16):
        n = 76 if p < 15 else 17
        A, B, start = {5: (Q(9, 100), 92, 1630), 6: (Q(2, 25), 160, 2670)}.get(
            p, (Q(3, 50), 2500, 31657))
        assert 64 <= A*n*p*p
        r = reverse(p, n, A, B)
        if p == 5:
            pieces = [direct(p, n, A, B, Q(1, i) if i < 8 else Q(0), Q(1, i))
                      for i in range(1, 9)]
            result = sum(num for num, _ in pieces), min(ratio for _, ratio in pieces)
        elif p < 15:
            result = direct(p, n, A, B, Q(0), Q(1))
        else:
            result = large(A, B)
        print(p, n, A, B, *r, *result, flush=True)
        assert A*start+B < Q(4*start, 27)-Q(2, 3)
    print('PASS all rational bounds')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
