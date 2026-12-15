"""Exact checks of the coefficientwise convolution proof. Standard library only."""

from fractions import Fraction as Q
from itertools import product
from math import comb
from random import Random


def weights(c, offset, n):
    """Equality profile through degree n, with w[0]=w[1]=1."""
    w = [Q(1), Q(1)]
    for j in range(1, n):
        w.append((1 - c / (j + offset + 1)) * w[j] ** 2 / w[j-1])
    return w


def product_row(a, b, n):
    return [a[i] * b[n-i] for i in range(n+1)]


def times(f, g):
    r = [Q(0)] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            r[i+j] += x*y
    return r


def deficit(a, b, n, c, s, t):
    u = product_row(a, b, n)
    v = product_row(a, b, n-1)
    w = product_row(a, b, n+1)
    return [(n+s+t+1-c)*x - (n+s+t+1)*y for x, y in zip(times(u, u), times(v, w))]


def transport(a, b, n, check_secants=True):
    """Calculate h by the prefix identity and independently by the two-point recursion."""
    u = product_row(a, b, n)
    v = product_row(a, b, n-1) + [0]
    r = [0] + [a[i-1]/a[i] for i in range(1, n+1)]
    t = [b[n-i-1]/b[n-i] for i in range(n)] + [0]
    h = [[Q(0)]*(n+1) for _ in range(n+2)]
    h[n+1] = [Q(1)]*(n+1)
    for i in range(1, n+1):
        for x in range(i):
            for y in range(i, n+1):
                k = x+y+1-i
                h[i][k] += (v[x]*u[y] - u[x]*v[y]) / (v[i-1]*u[k])
    for i in range(n+1):
        for k in range(n+1):
            assert 0 <= h[i][k] <= h[i+1][k] <= 1
            if k < n:
                assert r[i]/r[k+1]*h[i][k+1] + t[i]/t[k]*(1-h[i+1][k]) == 1
            if i and k:
                assert r[i]*h[i][k] == r[k]*h[k][i]
    if check_secants:
        prev = {}
        for i in range(n):
            for k in range(i+1, n+1):
                lam = r[i]*t[k]/(r[k]*t[i])
                m = (t[i]-t[k])/(r[k]*t[i]-r[i]*t[k])
                assert 0 <= lam < 1
                assert m >= prev.get((i-1, k), 0) and m >= prev.get((i, k-1), 0)
                prev[i, k] = m
                expected = (1-lam)*m
                if k < n:
                    expected += lam*h[i][k+1]/r[k+1]
                assert h[i+1][k]/r[k] == expected
    return h


def reference(n, c, s, t):
    a, b = weights(c, s, n+1), weights(c, t, n+1)
    u, v = product_row(a, b, n), product_row(a, b, n-1)
    h = transport(a, b, n, c > 0)
    d = deficit(a, b, n, c, s, t)
    expected = [Q(0)] * (2*n+1)
    for i in range(n+1):
        for k in range(n+1):
            expected[i+k] += (1-c)*u[i]*u[k]*(h[i+1][k]-h[i][k])
        expected[i] += s*a[0]*(b[n]*u[i]-b[n+1]*(v[i] if i < n else 0))
        expected[i+n] += t*b[0]*(a[n]*u[i]-a[n+1]*(v[i-1] if i > 0 else 0))
    assert expected == d and min(d) >= 0
    if 0 < c < 1:
        assert min(d[1:-1]) > 0
    return d


def concave_tests():
    """Test the transport lemma with rates outside the equality family."""
    rng = Random(118013)
    hits = 0
    for n in range(1, 17):
        for _ in range(4):
            profiles = []
            for side in range(2):
                increments = sorted((rng.randrange(1, 12) for _ in range(n)), reverse=True)
                r, w = 0, [Q(1)]
                for value in increments:
                    r += value
                    w.append(w[-1] / r)
                profiles.append(w)
            transport(*profiles, n)
            hits += (n+1)**2
    return hits


def shell(x, degree):
    """Layers of the symmetric sequence x[i] x[degree-i]."""
    previous = 0
    for j in range(degree//2 + 1):
        y = x[j]*x[degree-j]
        assert y >= previous
        if y > previous:
            yield j, y-previous
        previous = y


def interval_tests():
    """Expand all two-sided truncations in mixtures of translated profiles."""
    total = 0
    for c, s, t in product((Q(0), Q(1, 9), Q(8, 9), Q(1)), (0, Q(2, 3)), (0, 2)):
        length = 9
        a, b = weights(c, s, 2*length+1), weights(c, t, 2*length+1)
        x = [Q(comb(7, j-1)) if 1 <= j <= 8 else 0 for j in range(2*length+2)]
        y = [Q(3**j * comb(6, j-2)) if 2 <= j <= 8 else 0 for j in range(2*length+2)]
        for n in range(1, length+1):
            d = deficit([p*q for p, q in zip(a, x)], [p*q for p, q in zip(b, y)], n, c, s, t)
            ref = {}
            for degree in range(2*n+1):
                value = 0
                for i, dx in shell(x, degree):
                    for j, dy in shell(y, 2*n-degree):
                        m = n-i-j
                        if (i, j) not in ref:
                            ref[i, j] = (deficit(a[i:], b[j:], m, c, s+i, t+j) if m
                                        else [(1+s+i+t+j-c)*(a[i]*b[j])**2])
                            assert min(ref[i, j]) >= 0
                        value += dx*dy*ref[i, j][degree-2*i]
                assert d[degree] == value >= 0
                total += 1
    return total


def literal(patterns, n):
    """All length-n words ending in one, with overlapping occurrences."""
    row = [0] * (n+1)
    for prefix in product("01", repeat=n-1):
        w = "".join(prefix) + "1"
        k = sum(w.startswith(p, i) for p in patterns for i in range(n))
        row[k] += 1
    while not row[-1]:
        row.pop()
    return row


def pattern_tests():
    # base, extras, degree shift, sharp degree-scaled constant
    data = [(("10", "011"), 0, Q(8, 9)), (("01", "100"), 0, Q(7, 9)),
            (("10", "011", "0111"), 0, Q(500025, 528529)),
            (("10", "110", "1110"), 1, Q(92, 143)),
            (("01", "001", "0001", "00001"), 0, Q(1)),
            (("10", "110", "1110", "11110"), 1, Q(1))]
    rows = [(literal(p, m), s, c) for p, s, c in data for m in (5, 8, 12)]
    hits = 0
    for (a, s, c1), (b, t, c2) in product(rows, repeat=2):
        c = min(c1, c2)
        nmax = len(a)+len(b)-2
        for n in range(1, nmax+1):
            d = deficit(a+[0]*(n+2), b+[0]*(n+2), n, c, s, t)
            assert min(d) >= 0 and sum(d) > 0
            verify_defect(a+[0]*(n+2), b+[0]*(n+2), n, c, s, t, d)
            hits += len(d)
    return hits


def fibonacci_row(n):
    """First six columns, computed by appending bits before the final one."""
    state = {("", 0): 1}
    for i in range(n):
        new = {}
        for (suffix, k), value in state.items():
            for bit in ("01" if i+1 < n else "1"):
                w = suffix + bit
                j = k + w.endswith("10") + w.endswith("011")
                if j <= 5:
                    key = w[-2:], j
                    new[key] = new.get(key, 0) + value
        state = new
    return [sum(v for (_, k), v in state.items() if k == j) for j in range(6)]



def local_defect(a, i, c, s):
    if i == 0:
        return a[0]**2
    return a[i]**2-Q(i+s+1, i+s+1-c)*a[i-1]*a[i+1]


def verify_defect(a, b, n, c, s, t, polynomial):
    """Check every even coefficient after removing the two input defects."""
    for i in range(n+1):
        x = local_defect(a, i, c, s)
        y = local_defect(b, n-i, c, t)
        assert x >= 0 and y >= 0
        assert polynomial[2*i] >= (n+s+t+1-c)*x*y
    assert sum(polynomial) == (n+s+t+1-c)*local_defect(times(a[:n+2], b[:n+2]), n, c, s+t)
    return n+1


def extra_defects():
    """Inputs with independent support offsets and nonintegral shifts."""
    rng = Random(281)
    hits = 0
    for c, s, t in product((Q(0), Q(3, 11), Q(1)), (Q(0), Q(5, 8)), (Q(0), Q(4, 3))):
        for _ in range(6):
            rows = []
            for u in (s, t):
                x = weights(c, u, 12)
                lo, hi = rng.randrange(5), rng.randrange(5, 13)
                ratios = sorted([rng.randrange(1, 6) for _ in x], reverse=True)
                y = [Q(1)]
                for r in ratios:
                    y.append(y[-1]*r)
                rows.append([x[i]*y[i] if lo <= i <= hi else 0 for i in range(len(x))])
            a, b = rows
            for n in range(1, 12):
                coeffs = deficit(a, b, n, c, s, t)
                assert min(coeffs) >= 0
                hits += verify_defect(a, b, n, c, s, t, coeffs)
    return hits


def order_test():
    # Truncation of the total score does not impose individual cutoffs.
    a = fibonacci_row(400)
    h = times(a, times(a, a))
    assert h[3:6] == [8312521313, 3940312031115, 1499265675762744]
    assert 5*(1-h[3]*h[5]/h[4]**2) < Q(436, 441)
    w = [Q(2), Q(3), Q(5, 2), Q(8, 6), Q(13, 24), Q(21, 120)]
    h = times(w, times(w, w))
    assert 5*(1-h[3]*h[5]/h[4]**2) == Q(99564, 101761)


if __name__ == "__main__":
    order_test()
    print(f"{extra_defects():,} extra even-degree bounds with shifted, truncated rows.")
    checks = 0
    for n, c, s, t in product(range(1, 13),
                               (Q(0), Q(1, 19), Q(1, 2), Q(8, 9), Q(1)),
                               (0, Q(1, 2), 4), (0, Q(2, 3), 2)):
        checks += len(reference(n, c, s, t))
    print(f"{checks:,} exact reference coefficients with both boundary corrections.")
    print(f"{concave_tests():,} transport inequalities for independent concave rates.")
    print(f"{interval_tests():,} coefficients checked against the layer decomposition.")
    print(f"{pattern_tests():,} coefficients from literal words in six families.")
