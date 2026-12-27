"""Independent checks for fixed-rate.md using only exact arithmetic.

The shifted polynomial tests check all integers on each claimed ray.
Literal word counts test the support cases, the four orientations,
the two boundary terms, and every optimizer at p=6 in the sample.
"""

from fractions import Fraction as Q
from math import comb, factorial, prod

from check_index import literal_rows


def coefficients(f, degree):
    """Reconstruct a polynomial from its forward differences at zero."""
    values = [f(i) for i in range(degree+1)]
    answer = [0]*(degree+1)
    basis = [1]
    for j in range(degree+1):
        q, r = divmod(values[0], factorial(j))
        assert not r
        for i, v in enumerate(basis):
            answer[i] += q*v
        basis = [u-j*v for u, v in zip([0]+basis, basis+[0])]
        values = [v-u for u, v in zip(values, values[1:])]
    for x in (-1, degree+1):
        assert f(x) == sum(v*x**i for i, v in enumerate(answer))
    return answer


def positive(f, degree):
    result = coefficients(f, degree)
    assert min(result) > 0, result
    return result


def parts(b, e, n):
    t = 2*n-e
    num = (n+1-e)*(n+2-e)*(n-2)*(t-3)*b*(b-1)*factorial(b)
    den = (t+1)*(t+2)*prod(t+i for i in range(1, b+1))
    return num, den


def curve(p, u):
    return 4*u**(p-2)/sum(u**i for i in range(p))**2


def score(k):
    return Q(*parts(3, 0, k))


def check_bounds():
    for b, e, a, d, n0 in ((3, 0, 4, 27, 7), (3, 1, 4, 27, 6),
                           (4, 0, 4, 49, 5), (4, 1, 3, 35, 5)):
        def gap(n):
            num, den = parts(b, e, n)
            return a*den-d*num

        assert all(gap(n) > 0 for n in range(3, n0))
        positive(lambda x: gap(x+n0), b+2)

    def small(b):
        return 4*42*prod(b+i for i in range(1, 6))-24*120*(b+3)**2*b*(b-1)

    positive(lambda x: small(x+4), 5)
    assert positive(lambda x: (x+7)**2*(x+3)*(x+11)-(x+8)**2*(x+5)**2, 3) == [17, 108, 29, 2]
    assert coefficients(lambda x: 3*(x+2)*(x+4)*(x+5)-4*(2*x+5)*(2*x+6), 3) == [0, 26, 17, 3]

    def orientation(k):
        l = (k-2)*(2*k-3)
        return l*(2*k+3)*(2*k+4)-(l+k-1)*(2*k+1)**2

    assert positive(lambda x: orientation(x+3), 3) == [25, 130, 96, 16]

    def fall(x):
        a, b = parts(3, 0, 6+x)
        c, d = parts(3, 0, 7+x)
        return a*d-b*c

    positive(fall, 8)
    assert score(3) < score(4) < score(5) < score(6) == Q(864, 5915)
    assert score(12) < curve(6, Q(5, 6)) < Q(1, 8) < score(11)
    assert Q(159, 28)**2 > 32
    print("Fixed rates. Four integer rays, orientation bounds and the 11/12 switch.")


def fixed(p, n, k, e, rho, d, rows):
    mid = rows[n, k]
    lo = rows.get((n, k-1), {})
    hi = rows.get((n, k+1), {})
    r, s = k+rho, k+d
    for i in range(r//2+2):
        possible = 2*i <= r and s+r+(p-2)*i+e*(2*i == r) <= n
        assert (i in mid) == possible
    if not hi:
        return Q(0)
    l, m, h = map(max, (lo, mid, hi))
    if l+h <= 2*m:
        return Q(0)
    assert l+h == 2*m+1
    value = Q((k+1)*(k+2)*lo[l]*hi[h], mid[m]**2)
    if m == r//2:
        assert r == 2*m+1 and (l, h) == (m, m+1)
        slack = n-e-(m+1)*p-s-1
        x, t = slack+p+1, s+1
        q, q0 = comb(slack+p+t, t), comb(slack+t, t)
        assert lo[l]*x*(x+1) == s*t*q
        assert mid[m]*x == (m+1)*(q-q0)*x+e*q*t
        assert hi[h] == q0
        assert value < curve(p, Q(x, x+t))
        return value
    v = n-(s+r+(p-2)*m+p-4)
    assert p >= 5 and (l, h) == (m+1, m) and v in (0, 1)
    assert value < Q(1, 2)
    if p >= 7:
        assert value < Q(4, p*p)
    if p == 6:
        if m or not v or k == 2:
            assert value < Q(1, 9)
        else:
            assert value <= score(k)
            assert (value == score(k)) == (e == d == 0)
    return value


def check_words(limit=48):
    directions = [("10", "0", 1, 1, 0), ("01", "1", 1, 0, 0),
                  ("01", "0", 0, 0, 0), ("10", "1", 0, 0, 1)]
    centers = 0
    optima = {K: [] for K in range(1, 12)}
    for p in range(2, 11):
        for base, first, e, rho, d in directions:
            last = str(1-int(first))
            for a in range(p+1):
                rows = literal_rows(base, first*(a+1)+last*(p-a+1), limit)
                for n, k in rows:
                    if k == 0:
                        continue
                    centers += 1
                    h = fixed(p, n, k, e, rho, d, rows)
                    if p >= 6:
                        for K in range(1, min(k, 11)+1):
                            if h >= Q(1, 8):
                                assert h <= score(max(K, 6))
                                if h == score(max(K, 6)):
                                    optima[K].append((p, base, first, k, n, a))
    for K, winners in optima.items():
        k = max(6, K)
        assert sorted(winners) == [(6, "01", "0", k, 2*k+3, a) for a in range(7)]
    print(f"{centers} fixed centers through length {limit}, all splits at 2 <= p <= 10.")
    print("All 77 sampled equalities at P=6, cutoffs 1 through 11.")


if __name__ == "__main__":
    check_bounds()
    check_words()
