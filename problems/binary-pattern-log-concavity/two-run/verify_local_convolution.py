"""Verify the local convolution identity and its two-sided corollaries exactly."""

from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random

from verify_convolution import fibonacci_row, times


def scale(c, x):
    # At x=c=1 the associated share is zero.
    return x/(x-c) if x != c else Q(0)


def residual(a, i, c, s):
    if not a[i+1]:
        return Q(1)
    return 1 - scale(c, i+s+2)*a[i]*a[i+2]/a[i+1]**2


def parallel(u, v):
    return u*v/(u+v) if u+v else Q(0)


def shares(a, b, m, rate):
    """Construct p from cumulative row sums, including empty prefixes."""
    p = [Q(0)]
    carry = Q(0)
    seen = False
    for i in range(m+1):
        j = m-i
        seen |= bool(a[i])
        carry += rate*a[i]*b[j] - a[i]*b[j+1]
        v = a[i+1]*b[j]
        p.append(carry/v if v else Q(seen))
        assert carry == v*p[-1]
    assert p[-1] == 1
    return p


def excess(p, i, j, c, s, t):
    x, y = i+s, j+t
    total = x+y
    if not i:
        return scale(c, y)-scale(c, total)
    if not j:
        return scale(c, x)-scale(c, total)
    z, w = p[i-1], 1-p[i]
    a = z-(x-c)/(total-c)
    b = w-(y-c)/(total-c)
    direct = scale(c, x)*z*z+scale(c, y)*w*w+2*(1-z)*(1-w)-scale(c, total)
    squares = (a+b)**2
    for d, v in ((x-c, a), (y-c, b)):
        if d:
            squares += c*v*v/d
        else:
            assert v == 0
    assert direct == squares
    return direct


def verify(a, b, c, s=0, t=0, *, d=None, u=0, v=0):
    """Check the signed identity even when neither row is log-concave."""
    n, k = len(a)-1, len(b)-1
    a, b = list(map(Q, a)), list(map(Q, b))
    h = times(a, b)
    a += [Q(0)]*(k+2)
    b += [Q(0)]*(n+2)
    count = 0
    for m in range(n+k):
        if not h[m]*h[m+1]:
            continue
        rate = h[m+1]/h[m]
        p = shares(a, b, m, rate)
        observed = 1-scale(c, m+2+s+t)*h[m]*h[m+2]/h[m+1]**2 if m+2 < len(h) else Q(1)
        transported = Q(0)
        lower = Q(0)
        for i in range(m+1):
            j = m-i
            prod = a[i]*b[j]
            left = p[i+1]*a[i+1]*b[j]
            right = (1-p[i])*a[i]*b[j+1]
            assert left+right == rate*prod
            if not prod:
                assert left == right == 0
                continue
            x, y = residual(a, i, c, s), residual(b, j, c, t)
            transported += (left*left*x+right*right*y)/prod
            if min(x, y) < 0:
                lower = None
            if lower is not None:
                # With no successor, that coordinate cannot be incremented.
                # Its effective stiffness is infinite, not the formal value 1.
                term = y if not a[i+1] else x if not b[j+1] else parallel(x, y)
                lower += prod*term
        slack = Q(0)
        for i in range(m+3):
            j = m+2-i
            rem = excess(p, i, j, c, s, t)
            assert rem >= 0
            slack += rem*a[i]*b[j]
        assert observed*rate**2*h[m] == transported+slack
        if lower is not None:
            assert observed*h[m] >= lower
        if d is not None:
            assert lower is not None and all(0 <= z <= 1 for z in p)
            assert lower*(n+k+u+v-m) >= h[m]*d
        count += 1
    return count


def profile(n, c, d, s, u, tilt):
    row = [Q(1)]
    if n:
        row.append(tilt)
    for i in range(1, n):
        ratio = (1-c/(i+1+s))*(1-d/(n-i+1+u))
        row.append(ratio*row[-1]**2/row[-2])
    return row


def distance(a, i):
    """Use only with strict log-concavity and a positive initial term."""
    if i <= 1:
        return Q(i)
    return a[i-1]**2/(a[i-1]**2-a[i-2]*a[i])


def measured(a, b, k):
    """Upper-row bound with actual distances, plus the direct value."""
    h = times(a, b)
    r = k+1
    upper = Q(0)
    for i in range(r+1):
        x = distance(a, i)+distance(b, r-i)
        upper += a[i]*b[r-i]*x/(x-1)
    direct = r*(1-h[k-1]*h[k+1]/h[k]**2)
    bound = r*(1-h[k+1]/upper)
    assert bound <= direct
    if k == 1:
        assert bound == direct
    return bound, direct


def both_rows(a, b, m, q):
    """Allocate a varying fraction of each raw gap to each side of (4)."""
    def split(row, i):
        gap = 1-row[i]*row[i+2]/row[i+1]**2
        left = (q if i % 2 else 1-q)*gap
        return 1/left, (gap-left)/(1-left)

    def columns(row):
        pairs = [split(row, i) for i in range(m+1)]
        return [Q(0), Q(1)]+[d for d, _ in pairs], [v for _, v in pairs]

    D, u = columns(a)
    E, v = columns(b)
    h = times(a, b)
    rate = h[m+1]/h[m]
    p = shares(a, b, m, rate)
    bottom = slack = Q(0)
    for i in range(m+1):
        j = m-i
        x = p[i+1]*a[i+1]*b[j]
        y = (1-p[i])*a[i]*b[j+1]
        bottom += a[i]*b[j]*parallel(u[i], v[j])
        slack += (u[i]*x-v[j]*y)**2/((u[i]+v[j])*a[i]*b[j])
    top = Q(0)
    for i in range(m+3):
        j = m+2-i
        den = D[i]+E[j]-1
        top += a[i]*b[j]*(1+1/den)
        if i*j:
            x = p[i-1]-(D[i]-1)/den
            y = 1-p[i]-(E[j]-1)/den
            slack += a[i]*b[j]*((x+y)**2 + (x*x/(D[i]-1) if i > 1 else 0)
                                 + (y*y/(E[j]-1) if j > 1 else 0))
    assert rate**2*(h[m]-bottom) == top+slack
    assert top*h[m] <= h[m+1]**2*(1-bottom/h[m])


def examples():
    rows = {n: list(map(Q, fibonacci_row(n))) for n in (25, 30, 100, 400, 1000)}
    count = 0
    for n, k, i in product(rows, rows, range(1, 5)):
        a, b = rows[n], rows[k]
        bound, direct = measured(a, b, i)
        assert bound > Q(8, 9)
        for q in (Q(1, 3), Q(1, 2), Q(4, 5)):
            both_rows(a, b, i-1, q)
            count += 1
    print(f"{count:,} exact two-row decompositions with nonconstant factors.")
    for k in range(1, 5):
        low, actual = measured(rows[400], rows[400], k)
        print(f"n1=n2=400, k={k}: bound {float(low):.7f}, observed {float(actual):.7f}")


def tests():
    # The zero pattern can move independently in the two inputs.
    rng = Random(7137)
    signed = 0
    for _ in range(120):
        a, b = ([Q(0)]*rng.randrange(4) +
                [Q(rng.randrange(1, 5)) for _ in range(rng.randrange(1, 8))]
                for _ in range(2))
        for c, s, t in [(Q(0), 0, 0), (Q(1), 0, 0), (Q(8, 9), Q(1, 2), Q(4, 5)),
                        (Q(1), 0, Q(2, 3))]:
            signed += verify(a, b, c, s, t)
    print(f"{signed:,} signed identities, including zeros and nonconcave rows.")

    finite = 0
    for n, k, c, d, shifted in product((0, 1, 3, 7), (1, 2, 5), (Q(0), Q(8, 9), Q(1)),
                                      (Q(0), Q(3, 5), Q(1)), (False, True)):
        s, t, u, v = (Q(1, 2), Q(3, 4), Q(0), Q(2, 3)) if shifted else (0, 0, 0, 0)
        a = profile(n, c, d, s, u, Q(3, 2))
        b = profile(k, c, d, t, v, Q(2, 5))
        finite += verify(a, b, c, s, t, d=d, u=u, v=v)
    print(f"{finite:,} two-sided inequalities on exact tilted profiles.")

    for n, k in product(range(1, 7), repeat=2):
        a = [Q(comb(n, i)) for i in range(n+1)]
        b = [Q(comb(k, i)) for i in range(k+1)]
        assert times(a, b) == [comb(n+k, i) for i in range(n+k+1)]
        verify(a, b, Q(1), d=Q(1))
    # The strengthened scalar theorem need not hold coefficientwise.
    assert times([Q(1), Q(1)], [Q(1), Q(1)])[1] - 4 == -2
    examples()
    # Exact prefix counts also exercise upper truncation.
    a, b = fibonacci_row(10), fibonacci_row(16)
    verify(a, b, Q(8, 9))
    print("Binomial endpoints and literal Fibonacci counts checked.")


if __name__ == "__main__":
    tests()
