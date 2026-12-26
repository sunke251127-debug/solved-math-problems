"""Rational bound for E(2,1), companion to 07-search-growth.md."""
from fractions import Fraction as Q
from math import comb, factorial, prod

from two_search_transport import saturation

HALF = Q(1, 2)


def check_rectangles(test, x0, x1, y0, y1):
    stack = [(x0, x1, y0, y1)]
    lower, pieces = 10**6, 0
    while stack:
        a, b, c, d = stack.pop()
        ratio = test(a, b, c, d)
        if ratio is None:
            continue
        if ratio < 1:
            assert max(b-a, d-c) > Q(1, 10**7), (a, b, c, d, ratio)
            if b-a >= d-c:
                mid = (a+b)/2
                stack.extend([(a, mid, c, d), (mid, b, c, d)])
            else:
                mid = (c+d)/2
                stack.extend([(a, b, c, mid), (a, b, mid, d)])
        else:
            pieces += 1
            lower = min(lower, ratio)
    return pieces, int(10**6*lower)


def reverse(p, n, A, B):
    h0 = Q(1, n)
    a0 = A*Q(13*p*p, 30)

    def rectangle(x, X, y, Y):
        if X < y:
            return None
        Y = min(Y, X)
        x = max(y, x)
        h = min(h0, Y)
        C = 3 if x-Y <= 7*h else Q(9, 4)
        factor = max(x, (1-Y-h)/3, x*(1-Y-h)/(X+2*h))
        bound = a0*factor/(Y+h)+B*x*y*Q(9, 5)
        return bound/(C*(1+2*X))**2

    return check_rectangles(rectangle, Q(0), 1+h0, Q(0), 1+h0)


def direct(p, n, A, B, drift):
    ell = p-2
    h0 = Q(1, n)
    # For x>=x1 only the coefficient 9/5 or 4 is needed.
    theta0 = Q(9, 5) if drift else Q(4)
    x1 = Q(ell, 4) if drift else Q(ell, 36)
    assert theta0*B*x1*x1 >= 16*ell**2
    x0 = Q(1, 1000)
    g = 1-p*saturation(p, (ell-1)*x0, x0)
    tail = 8*(1-3*x0)**2*g**2*(1-3*x0)**(ell-3)*x0**(2-ell)/factorial(ell)
    assert g > 0 and A*tail >= 16*ell**2

    def rectangle(x, X, D, F):
        h = min(h0, X, F) if drift else min(h0, X)
        g0 = 1-p*saturation(p, X+(ell-2)*h, h)
        assert g0 > 0
        H = (8*(1-3*h)**2*g0**2*(1+2*x/(2+x))*(1+x-3*h)**(ell-3)
             /prod(X+i*h for i in range(ell)))
        theta, C = theta0, Q(4)
        if drift:
            Y = X+ell*F
            v = Y/(1-h+Y)
            if ell*F <= x:
                C = min(C, 2+2*p*(p-1)*v**(p-2)*Y/(1-h))
            if D:
                c = min(HALF, (1-2*D)/(2-2*D-h))
                G = 1/(1-(X/(1-h+X))**p)/(1-p*c*saturation(p, Y, h))
                delta = ell*D/X
                C = min(C, G+(G-1/G)/delta+1/(G*(1+delta)))
            t = F+h
            u = max(0, ((1-h)*(ell-HALF)-5*X/2)/((X+ell*t)*(1+X)))
            v = (ell+HALF)/(1-h)
            assert u*t < 1
            theta = max(theta, 4/(1+2*F+4*h),
                        u*sum((1-u*t)**i for i in range(ell))-(2*v+t*v*v)*(1-u*D)**ell)
        return (A*H+B*theta)*x*x/(ell*C)**2

    return check_rectangles(rectangle, x0, x1, Q(0), HALF if drift else Q(0))


def large(A, B):
    # Scale x by p-1.  Use only the first seven terms.
    n, p0 = 17, 15
    A *= (p0-1)**2
    coeff = [HALF]+[Q(comb(p0, j+2), (p0-1)**(j+2)) for j in range(1, 7)]
    for j in range(7):
        coeff[j] *= prod(1-Q(r+1, n) for r in range(j))
    h = Q(1, 238)
    stop = Q(1, 32)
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
        A, B = (Q(1, 5), 200) if p < 7 else (Q(1, 10), 6000)
        assert 64 <= A*n*p*p
        r = reverse(p, n, A, B)
        d = direct(p, n, A, B, p < 7) if p < 15 else large(A, B)
        print(p, n, A, B, *r, *d, flush=True)
        z0 = 1630 if p < 7 else 31657
        assert A*z0+B < Q(z0-2, 3)
    print('PASS all rational bounds')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
