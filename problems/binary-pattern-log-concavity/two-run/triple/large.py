"""Two-length evaluator for k>=256. See ../triple-cutoffs.md."""

from collections import deque
from fractions import Fraction

from edges import LIMIT, require
from refined import box, get_jets, horner, proxy_coefficients
from rigorous import Interval, ONE, S


def multiply(f, g):
    a = [0]*(len(f)+len(g)-1)
    for i, p in enumerate(f):
        for j, q in enumerate(g):
            a[i+j] += p*q
    return a


Q = [1, 1, 1]
P = [1, 6, 3, 2, 1]
B = [2, 1, 1, 1]
DQ = [0, 1, 2]
DB = [0, 1, 2, 3]
DP = [0, 6, 6, 6, 4]
WEDGE = [2*i-j for i, j in zip(multiply(Q, DB), multiply(B, DQ), strict=True)]
QP = multiply(Q, P)
PDQ = multiply(P, DQ)
QDP = multiply(Q, DP)


def exact_div(a, b):
    q, r = divmod(a, b)
    require(r == 0, b, "coefficient division")
    return q


def last_coefficients(m, k):
    """T_m up to index k, retaining only the last 10 coefficients."""
    require(WEDGE[:3] == [0, 0, 1], WEDGE)
    h = m+1
    u = deque([0]*9+[2], maxlen=10)
    t = deque([0]*9+[h], maxlen=10)
    for i in range(1, k+1):
        # u_i and t_i are coefficients of lambda^h+mu^h and T_m.
        a = sum((h*DQ[j]-2*Q[j]*(i-j))*u[-j] for j in (1, 2))
        a += h*sum(WEDGE[j]*t[-j] for j in range(2, 6))
        u.append(exact_div(a, 2*i))
        b = sum((h*PDQ[j]-QDP[j]-2*(i-j+1)*QP[j])*t[-j] for j in range(1, 7))
        b += h*sum(WEDGE[j+2]*u[-1-j] for j in range(4))
        t.append(exact_div(b, 2*(i+1)))
    return t


def value_at(j, k, m):
    values = [last_coefficients(m+r, k+1) for r in range(-3, 2)]

    def c(d):
        # degree k+d and parameter m-d
        def t(a, b):
            return values[3-d-a][-2+d-b]
        if j == 0:
            return t(0, 0)+t(1, 1)+t(1, 2)-t(2, 0)-t(2, 1)
        if j == 1:
            return t(0, 0)+t(0, 1)-t(1, 0)
        if j == 2:
            return t(0, 0)-t(1, 0)
        return t(0, 0)

    x, y, z = c(-1), c(0), c(1)
    require(min(x, y, z) > 0, j, k, m)
    return Fraction((k+1+int(j == 3))*(y*y-x*z), y*y)


def candidates(j, k):
    """Enclose the minimizer of the convex degree-eight approximation."""
    require(0 <= j < 4 and k >= LIMIT, j, k)
    left, right = box(14000, 21000).a, box(14000, 21000).b
    t = ONE/k
    for _ in range(70):
        c = (left+right)//2
        y = Interval(c, c)
        h, coeffs = proxy_coefficients(y)
        derivative = horner(coeffs[j], t).der
        if derivative.b < 0:
            left = c
        elif derivative.a > 0:
            right = c
        else:
            # P'' >= 25, and derivative here denotes y*dP/dy.
            radius = (derivative.absolute()/(25*y)).b
            left, right = max(left, c-radius), min(right, c+radius)
        y = Interval(left, right)
        f, _ = get_jets(y, 3)
        lengths = k/(y*f[1])
        if (lengths.b-lengths.a)*100 < S:
            a, b = lengths.a//S, lengths.b//S
            if a == b:
                return [a, a+1]
            # If the enclosure crosses an integer, that integer is optimal.
            return [b]
    # Works also if k exceeds the resolution of the interval grid.
    return range(max(44*k, lengths.a//S), min(69*k, lengths.b//S+1)+1)


def large_column(j, k):
    best, m = min((value_at(j, k, m), m) for m in candidates(j, k))
    return best, m+k+int(j != 2)
