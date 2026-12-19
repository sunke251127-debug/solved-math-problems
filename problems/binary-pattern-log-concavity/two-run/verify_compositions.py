"""Exact checks for the composition theorem. Standard library only."""

from itertools import product
from math import comb


def convolution(f, g, n):
    values = [0] * (n + 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g[:n + 1 - i]):
                values[i + j] += a * b
    return values


def powers(w, n):
    mat = [[1] + [0] * n]
    for _ in range(n):
        mat.append(convolution(w, mat[-1], n))
    return mat


def direct(w, n):
    """Visit the 2^(n-1) subsets of interior cut positions."""
    row = [0] * (n + 1)
    for cuts in range(1 << (n - 1)):
        last, weight, parts = 0, 1, 0
        for j in range(1, n + 1):
            if j == n or cuts & (1 << (j - 1)):
                weight *= w[j - last] if j - last < len(w) else 0
                last, parts = j, parts + 1
        row[parts] += weight
    return row


def interval(v):
    active = [i for i, x in enumerate(v) if x]
    return not active or active[-1] - active[0] + 1 == len(active)


def lc(v):
    return interval(v) and all(a * c <= b * b for a, b, c in zip(v, v[1:], v[2:]))


def test_tails():
    passed = 0
    for v in product(range(4), repeat=5):
        good = True
        for d in range(5):
            w = (0,) + v[d:]
            # A gap is detected at a total no larger than the last active
            # position. The test of adjacent ratios uses total four.
            mat = powers(w, 5)
            for n in range(1, 6):
                b = [mat[s][n] for s in range(1, n + 1)]
                good &= interval(b)
                for s in range(1, n - 1):
                    good &= (s + 1) * (n - s) * b[s - 1] * b[s + 1] <= (
                        s * (n - s - 1) * b[s] ** 2)
        assert good == lc(v), v
        passed += good
    print(f"Tail converse: {4**5:,} weight vectors, {passed:,} satisfy the test.")


def test_triangle():
    instances = equality = direct_count = 0
    top = 24
    vectors = [v for k in range(1, 7) for v in product(range(1, 5), repeat=k) if lc(v)]
    vectors.extend(tuple(b**i for i in range(top)) for b in (1, 2, 3))
    for v in vectors:
        w = (0,) + v
        pos = list(w) + [0] * (top + 1)
        mat = powers(w, top)
        for n in range(1, 10):
            assert direct(w, n) == [mat[s][n] for s in range(n + 1)]
            direct_count += 1
        for s in range(1, top - 1):
            for n in range(s + 2, top + 1):
                for d in range((top - n) // 2 + 1):
                    a, b, c = n + 2*d, n + d, n
                    u, v0, w0 = mat[s][a], mat[s+1][b], mat[s+2][c]
                    left = u * w0 * comb(b - 1, s)**2
                    right = v0**2 * comb(a - 1, s - 1) * comb(c - 1, s + 1)
                    assert left <= right
                    if v0:
                        geometric = all(pos[1]*pos[j+1] == pos[2]*pos[j]
                                        for j in range(1, a + 1 - s))
                        assert (left == right) == geometric, (v, s, n, d)
                        equality += geometric
                    instances += 1
    print(f"Direct cut enumeration: {direct_count:,} rows. "
          f"Descending diagonals: {instances:,} comparisons, {equality:,} positive-center ties.")


def precedes(f, m):
    return all(f[j]*m[i] <= f[i]*m[j] for i in range(len(m)) for j in range(i, len(m)))


def test_mixed():
    rows = [(0,) + v for v in product(range(4), repeat=4) if any(v) and lc(v)]
    count = 0
    for m in rows:
        active = [f for f in rows if precedes(f, m)]
        for i, f in enumerate(active):
            for g in active[i:]:
                a = convolution(f, g, 16)
                b = convolution(m, a, 16)
                c = convolution(m, b, 16)
                for n in range(1, 17):
                    assert 3 * (n-2) * a[n] * c[n] <= 2 * (n-3) * b[n]**2
                    assert (n-2)*a[n]*b[n-1] <= (n-3)*a[n-1]*b[n]
                    count += b[n] > 0
    print(f"Products of two possibly different factors: {count:,} positive centers.")


def test_merge_identity():
    """Check the conditional expectation in §6.1 by enumerating marked parts."""
    from fractions import Fraction
    from math import prod

    n = 9
    m = [0] + [i*i for i in range(1, n+1)]
    weights = [[0] + [i**d for i in range(1, n+1)] for d in (0, 1, 2)]
    checks = 0
    for s in (1, 2, 3):
        gs = weights[:s]
        h = [1] + [0]*n
        for g in gs:
            h = convolution(h, g, n)
        b = convolution(m, h, n)
        total = [Fraction(0)]*(n+1)
        for x in product(range(1, n+1), repeat=s+1):
            t = sum(x)
            if t > n:
                continue
            mass = m[x[0]] * prod(g[i] for g, i in zip(gs, x[1:]))
            phi = sum(Fraction(g[x[0]+i], m[x[0]]*g[i]) for g, i in zip(gs, x[1:]))
            total[t] += mass * phi
        for t in range(s+1, n+1):
            assert total[t] == (t-s)*h[t]
            assert total[t]*b[t-1] <= total[t-1]*b[t]
            checks += 1

    # Reversing the assumed order need not work, already for s=1, n=3.
    g, m = [0, 1, 2, 4], [0, 1, 1, 1]
    assert lc(g[1:]) and lc(m[1:]) and precedes(m, g)
    b = convolution(m, g, 3)
    c = convolution(m, b, 3)
    assert 2*(1 - Fraction(g[3]*c[3], b[3]**2)) == Fraction(10, 9) < Fraction(3, 2)
    print(f"Merge identity: {checks} conditional comparisons and one reversed-order failure.")


def test_directions():
    total = failures = 0
    top = 19
    for k in range(1, 5):
        for w in product(range(4), repeat=k):
            if not lc(w):
                continue
            rows = powers((0,) + w, top)
            for u in range(1, 6):
                for v in range(u + 1):
                    for s in range(1, top - 2*u + 1):
                        for n in range(s + 2*(u-v), top - 2*v + 1):
                            left = rows[s][n]*rows[s+2*u][n+2*v]*comb(n+v-1, s+u-1)**2
                            right = rows[s+u][n+v]**2*comb(n-1, s-1)*comb(n+2*v-1, s+2*u-1)
                            assert left <= right, (w, u, v, s, n)
                            total += 1
    # A single weight law reverses every comparison at a slope greater than 1.
    top = 96
    rows = powers(list(range(top + 1)), top)
    for v in range(2, top // 3 + 1):
        for u in range(1, v):
            x, y, z = (rows[j*u][j*v] for j in (1, 2, 3))
            assert x*z*comb(2*v-1, 2*u-1)**2 > y*y*comb(v-1, u-1)*comb(3*v-1, 3*u-1)
            failures += 1
    print(f"Arithmetic progressions: {total:,} inequalities and {failures:,} strict reversals.")


if __name__ == "__main__":
    test_tails()
    test_triangle()
    test_mixed()
    test_merge_identity()
    test_directions()
