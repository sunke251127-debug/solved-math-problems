"""Independent word checks and exact degeneracies for alternation.py."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb

from alternation import Gap, Source, check, marks, merge, scan, tests
from finite import poly
from universal_tables import diagonal, limit, parameters, resolve
from interval_roots import between, intersect, positive, roots, sign


def polynomial_tests():
    # Repeated roots and endpoints are excluded by the strict inequalities.
    assert positive([0, 1, -1], 0, 3) == [(0, 1)]
    assert positive([], 1, 4) == []
    assert positive([1, -2, 1], 1, 4) == [(1, 4)]
    assert roots([0, -1, 1], 0, 1) == []
    assert positive([1, -2, 1], 0, 2) == [(0, 1), (1, 2)]
    r, = roots([-2, 0, 1], 1, 3)
    s, = roots(poly([-2, 0, 1], [-5, 1]), 1, 4)
    assert r == s
    t, = roots([-2 * 10**25 - 1, 0, 10**25], 1, 2)
    q = between(r, t)
    assert r < q < t
    assert 2 < q*q < F(2 * 10**25 + 1, 10**25)
    repeated = poly([-2, 0, 1], [-2, 0, 1])
    assert positive(repeated, 1, 2) == [(1, r), (r, 2)]
    p = poly(repeated, [6, -5, 1])
    assert roots(p, 1, 4) == [r, 2, 3]
    assert positive(p, 1, 4) == [(1, r), (r, 2), (3, 4)]
    assert list(intersect(positive([-2, 0, 1], 1, 4), positive([2, 0, -1], 1, 4))) == []
    # Two failures separated by just one irrational success remain distinct.
    def gap(a, b, n):
        return Gap(a, b, Source(n, 1, 1, "IV"), (a, b))
    separated = merge([gap(s, 3, 4), gap(1, r, 3)])
    assert len(marks(separated, 4, 3)) == 2
    assert len(marks(separated, 3, 3)) == 1
    assert len(marks(separated, 4, r)) == 1
    joined = merge([*separated, gap(F(7, 5), F(3, 2), 5)])
    assert len(marks(joined, 4, 3)) == 1 and joined[0].source.n == 3
    assert not marks(joined, 4, F(29, 10))
    print("Rational endpoints, repeated roots, shared irrational cuts and singleton returns passed.")


def brute(p, n, label, a):
    """All words ending in 1. Count overlapping hits at every offset."""
    base = "10" if label in ("I", "IV") else "01"
    u, v = ("0", "1") if label in ("I", "III") else ("1", "0")
    extra = u*a + v*(p+2-a)
    coeff = defaultdict(int)
    for prefix in product("01", repeat=n-1):
        w = "".join(prefix) + "1"
        i = sum(w.startswith(base, j) for j in range(n))
        j = sum(w.startswith(extra, j) for j in range(n))
        coeff[i+j, j] += 1
    return coeff


def counts(coeff, z, n):
    out = [F(0) for _ in range(2*n+2)]
    for (i, j), count in coeff.items():
        out[i] += count * z**j
    return out


def reference(P, K, z):
    j = K + int(K % 2 == 0)
    x = z / P**2
    # Read the Fibonacci polynomial from the binomial sum at this scalar.
    c = sum(comb(j-h, h)*x**h for h in range(j//2+1))
    return min(F(K+1, K+2), F(j+1, j+2)*(1-(j+1)*x**j/c**2))


def brute_checks():
    samples = [F(0), F(1, 3), F(1), F(3, 2), F(7), F(35), F(241, 2), F(1000)]
    cases = [(1, 1), (1, 2), (1, 4), (2, 2), (2, 4), (3, 3), (4, 5)]
    last = 10
    data = {}
    splits = 0
    for n in range(1, last+1):
        for p in range(1, last-1):
            for label in ("I", "II", "III", "IV"):
                coeff = brute(p, n, label, 1)
                for a in range(2, p+2):
                    assert coeff == brute(p, n, label, a)
                    splits += 1
                data[n, p, label] = [counts(coeff, z, n) for z in samples]

    checked = failures = low = 0
    for P, K in cases:
        limits = [reference(P, K, z) for z in samples]
        seen = [False]*len(samples)
        for n, gaps in scan(P, K, last, samples[-1]):
            if n == 0:
                continue
            forms = {(s.p, s.direction, s.k): (a, b) for s, a, b in tests(P, K, n)}
            assert all(k >= max(3, K) for _, _, k in forms)
            for p in range(P, last-1):
                for label in ("I", "II", "III", "IV"):
                    for m, (z, row) in enumerate(zip(samples, data[n, p, label])):
                        for k in range(K, 2*n+1):
                            if not row[k]:
                                continue
                            g = (k+1)*(1-row[k-1]*row[k+1]/row[k]**2)
                            if k <= 2:
                                # The independent enumeration keeps every supported center.
                                assert g > limits[m], (P, K, n, p, label, k, z)
                                low += 1
                            fail = g < limits[m]
                            expected = forms.get((p, label, k))
                            actual = expected is not None and all(sign(f, z) > 0 for f in expected)
                            assert fail == actual, (P, K, n, p, label, k, z, g, limits[m])
                            seen[m] |= fail
                            checked += 1
                            failures += int(fail)
            assert [any(g.left < z < g.right for g in gaps) for z in samples] == seen
        assert check(P, K, last, last, samples[-1])[1] == gaps
    assert failures and low
    print(f"{low:,} omitted low-score observations checked for strict inequality.")
    print(f"{splits:,} split comparisons, {checked:,} supported observations, "
          f"{failures:,} strict failures and all cumulative tables agree.")


def shortest():
    """Match the Lean enclosure to a direct word calculation on both sides."""
    lo = F(13153526317580972003, 10**18)
    hi = F(13153526317580972004, 10**18)
    coeff = brute(1, 8, "IV", 1)
    for K in (2, 3):
        g, = check(1, K, 8, 8, 14)[1]
        assert lo < g.left < hi and 14 < g.right
        assert g.source == Source(8, 1, 3, "IV")
        for z, fails in [(lo, False), (hi, True)]:
            b = counts(coeff, z, 8)
            assert (4 * (1 - b[2]*b[4]/b[3]**2) < reference(1, K, z)) == fails
        assert not check(1, K, 8, 8, lo)[1]
        assert check(1, K, 8, 8, hi)[1]
    print("Length-eight onset agrees with both rational bounds in the Lean proof.")


def equal_cutoffs():
    """Check endpoints and shortest lengths, allowing ties in the witnesses."""
    def bounds(k):
        for n, gaps in scan(1, k, 19, F(241, 2)):
            yield n, [(g.left, g.right, g.source.n) for g in gaps]

    a, b = list(bounds(2)), list(bounds(3))
    assert len(a) == 20 and a == b and a[-1][1]
    assert reference(1, 2, F(0)) == F(3, 4)
    assert reference(1, 3, F(0)) == F(4, 5)
    print("P=1: identical failure intervals and shortest lengths at cutoffs 2 and 3.")


def table_checks():
    # The shared scan drops whole subrectangles. Check the result against
    # all individual scans, including pairs just beyond the support bounds.
    compared = 0
    for M, upper in [(0, 0), (8, 8), (10, F(241, 2)), (12, 12), (12, 1000)]:
        tables = diagonal(M, upper)
        box = set(parameters(M))
        assert set(tables) <= box
        for P in range(1, M + 1):
            for K in range(1, M + 1):
                gaps = list(scan(P, K, M, upper))[-1][1]
                result = tables.get((P, K), [])
                # Ties for the first witness need not select the same source.
                def view(rows):
                    return [(g.left, g.right, g.source.n) for g in rows]
                assert view(result) == view(gaps), (P, K, M, upper)
                compared += 1
        if M == upper:
            assert resolve(M, M, tables) == (M, {})
    assert limit(1, 8) == 4 and limit(2, 8) == 3
    assert set(diagonal(8, 1000)) == {(1, 2), (1, 3)}
    print(f"{compared:,} separate scans agree with the shared parameter tables.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    polynomial_tests()
    brute_checks()
    shortest()
    equal_cutoffs()
    table_checks()
