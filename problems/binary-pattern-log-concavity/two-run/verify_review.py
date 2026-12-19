"""Independent exact checks for the 19 December 2026 contribution review.

Only the 75 Newton expansions certify all lengths for the columns tested.
The other finite checks illustrate specific parts of the linked arguments.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise, product
from math import comb as binomial
from math import factorial

# The Newton expansions reuse binomials across adjacent columns.
comb = lru_cache(maxsize=150_000)(binomial)


def rows(patterns, N):
    """Scan all words by the longest suffix that is a proper pattern prefix."""
    tails = {w[:i] for w in patterns for i in range(len(w))}

    def step(s, a):
        v = s + a
        return (
            max((t for t in tails if v.endswith(t)), key=len),
            sum(v.endswith(w) for w in patterns),
        )

    move = {(s, a): step(s, a) for s in tails for a in "01"}
    dp = {("", 0): 1}
    for n in range(1, N + 1):
        row, nd = defaultdict(int), defaultdict(int)
        for (s, k), cnt in dp.items():
            for a in "01":
                t, j = move[s, a]
                nd[t, k + j] += cnt
                if a == "1":
                    row[k + j] += cnt
        assert sum(row.values()) == 2 ** (n - 1)
        yield n, row
        dp = nd


def gaps(patterns, N, offset):
    for n, b in rows(patterns, N):
        for k in range(1, max(b) + 1):
            assert b[k] > 0
            yield (k + 1 + offset) * (1 - Q(b[k - 1] * b[k + 1], b[k] ** 2)), n, k


def check_triples():
    for a, d, e, target, n0 in [
        ("10", "0", 0, Q(500025, 528529), 29),
        ("01", "1", 0, Q(5299, 5808), 14),
        ("01", "0", 0, Q(222, 275), 12),
        ("10", "1", 1, Q(92, 143), 14),
    ]:
        patterns = [a] + [d + ("1" if d == "0" else "0") * i for i in (2, 3)]
        g, n, k = min(gaps(patterns, 120, e))
        print(patterns, g, n, k)
        assert (g, n, k) == (target, n0, 2)
        for q in (4, 5, 8):
            pats = [a] + [d + ("1" if d == "0" else "0") * i for i in range(2, q + 1)]
            assert min(gaps(pats, 120, e))[0] > 1


def fib(n):
    f, g = 0, 1
    for _ in range(n):
        f, g = g, f + g
    return f


def column(n, k):
    return sum(comb(r, k + 2 - r) * comb(n - r, k) for r in range((k + 3) // 2, k + 3))


def sharp_differences(k):
    """Return the Newton coefficients of Q_k, starting at the first interior row."""
    assert k % 2 and k > 0
    m = k + 1 + (k + 4) // 2
    f2 = fib(k + 3) ** 2
    row = []
    for n in range(m, m + 2 * k + 1):
        x, b, y = (column(n, s) for s in (k - 1, k, k + 1))
        row.append(k * (f2 + 1) * b * b - (k + 1) * f2 * x * y)
    diffs = []
    while row:
        diffs.append(row[0])
        row = [b - a for a, b in pairwise(row)]
    return diffs


def check_fib():
    assert [column(7, k) for k in (2, 3, 4)] == [31, 16, 1]
    # Coarsening every higher layer to the same Newton factor loses sharpness.
    bottom = comb(5, 2) * comb(4, 4)
    assert 4 * (1 - Q(3, 4) - Q(bottom, 16**2)) == Q(27, 32) < Q(61, 64)
    for n, b in rows(["10", "011"], 50):
        if n >= 4:
            assert b[1] ** 2 - 2 * b[0] * b[2] == -(n - 3) * (n - 25)
        for k in range(max(b) + 1):
            if n >= k + 2:
                assert column(n, k) == b[k]

    total = 0
    for k in range(1, 150, 2):
        d = sharp_differences(k)
        assert len(d) == 2 * k + 1 and d[-1] == 0 and min(d[:-1]) > 0, k
        total += len(d) - 1
    assert total == 11_250
    print("75 odd columns through 149, positive Newton coefficients below degree 2k", total)


# Quartic and the n=283 transition. Arrays use ascending powers of t=1/n.
def check_quartic():
    def add(*rows):
        return [
            sum(r[i] if i < len(r) else 0 for r in rows) for i in range(max(map(len, rows)))
        ]

    def mul(a, b):
        v = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[i + j] += x * y
        return v

    def scale(a, v):
        return [c * v for c in a]

    def ch(j, k):
        v = [Q(1)]
        for i in range(k):
            v = mul(v, [Q(1, i + 1), -Q(j + i, i + 1)])
        return v

    def F(z):
        return 4 * z**4 - 10 * z**3 - 30 * z**2 - 16 * z - 3

    def P(z):
        return 16 * z**5 - 132 * z**4 - 344 * z**3 - 329 * z**2 - 122 * z - 19

    def B(z):
        a = add(ch(2, 3), scale(ch(1, 3), z))
        b = add(ch(3, 4), scale(ch(2, 4), 2 * z))
        c = add(ch(4, 5), scale(ch(3, 5), 3 * z), scale(ch(2, 5), z * z))
        return mul(a, c), mul(b, b)

    assert F(Q(4413436023838113, 10**15)) < 0 < F(Q(4413436023838114, 10**15))
    for z in map(Q, range(11)):
        ac, b2 = B(z)
        # Each identity becomes a polynomial of degree at most 7 in z
        # after multiplying out the common powers of 2*z+1.
        e = [
            Q(4, 5) * (1 - 4 * z**3 / (1 + 2 * z) ** 2),
            -Q(16, 5) * F(z) / (2 * z + 1) ** 3,
            -Q(16, 5) * P(z) / (2 * z + 1) ** 4,
        ]
        assert mul(e, b2)[:3] == scale(add(b2, scale(ac, -1)), 4)[:3]
    ac, b2 = B(Q(9, 2))

    def ev(v, n):
        return sum(c * Q(1, n) ** i for i, c in enumerate(v))

    def G(n):
        return 4 * (1 - ev(ac, n) / ev(b2, n))

    assert G(282) > G(283) < G(284)
    print("Quartic, second coefficient, and n=283 local comparison checked")


def check_one_sided():
    # Force two conditional laws to have the same mean, with rational tilt t.
    def conv(f, g, k):
        return sum(v * g[k - i] for i, v in enumerate(f) if 0 <= k - i < len(g))

    count = 0
    for m in range(1, 7):
        F = [1 + ((i + 1) ** 2 % 7) for i in range(m + 1)]
        for n in range(1, 7):
            G = [comb(n, j) for j in range(n + 1)]
            for k in range(1, m + n):
                for t in (Q(1, 4), Q(1), Q(3)):
                    P = [v * t**i for i, v in enumerate(F)]
                    r = conv(P, G, k)
                    law = [(i, v * G[k - i] / r) for i, v in enumerate(P) if 0 <= k - i <= n]
                    mu = sum(i * q for i, q in law)

                    def moment(j, mu=mu, law=law):
                        return sum(q * (i - mu) ** j for i, q in law)

                    beta = moment(3) / moment(2)
                    w = [
                        1 + ((i - mu) * beta - (i - mu) ** 2) / (4 * m * m)
                        for i in range(m + 1)
                    ]
                    assert min(w) > 0
                    assert all(y * y >= x * z for x, y, z in zip(w, w[1:], w[2:]))
                    for truncate in (0, 1):
                        f = [
                            v * w[i] if not truncate or 0 <= k - i <= n else Q(0)
                            for i, v in enumerate(P)
                        ]
                        h = conv(f, G, k)
                        assert (
                            sum(i * v * G[k - i] for i, v in enumerate(f) if 0 <= k - i <= n)
                            == h * mu
                        )
                        for j in (k - 1, k + 1):
                            assert conv(f, G, j) * r <= conv(P, G, j) * h
                        count += 1
    c = Q(6, 5) ** 2
    assert 4 * c / (2 + c) ** 2 == Q(900, 1849) < 1 / c == Q(25, 36)
    assert Q(6, 5) - 2 * Q(5, 6) == -Q(7, 15)
    assert Q(4, 3) - 2 * Q(3, 4) == -Q(1, 6)
    assert count == 1296
    print("Conditional comparison, exact cases:", count)


def check_hermite():
    """Bracket the two step-three contacts using exact rational arithmetic."""

    def determinant(m, a, modified):
        def coeff(k):
            return sum(
                a ** (k - 2 * v) / (factorial(k - 2 * v) * factorial(v))
                for v in range(k // 2 + 1)
            )

        def value(k):
            return coeff(k - 1) + 2 * a * coeff(k) if modified else coeff(k)

        return value(m) ** 2 - value(m - 3) * value(m + 3)

    for m, lo, modified in [(7, 4971138902319273, False), (20, 3814013263413586, True)]:
        assert determinant(m, Q(lo, 10**16), modified) < 0
        assert determinant(m, Q(lo + 1, 10**16), modified) > 0
    print("Exact brackets for step-three contacts at 7 and 20 checked")


def check_switches():
    # G(n,k) - G(n,k+1) changes sign at the two indicated consecutive n.
    def step(f, n, k):
        a, b, c, d = [f(n, j) for j in range(k - 1, k + 3)]
        return (k + 1) * (1 - Q(a * c, b * b)) - (k + 2) * (1 - Q(b * d, c * c))

    for k, n in zip(range(2, 11, 2), [26, 77, 329, 1690, 9339]):
        assert step(column, n - 1, k) < 0 < step(column, n, k)
    for p, k, n in [(1, 2, 9), (1, 4, 18), (1, 6, 62), (1, 8, 2308), (2, 2, 68)]:

        def iv(n, k, p=p):
            polys = [{0: 1}]
            for j in range(1, k + 1):
                out = defaultdict(int)
                for i, v in polys[j - 1].items():
                    for t in range(1, p + 1):
                        out[i + t] += v
                if j >= 2:
                    for i, v in polys[j - 2].items():
                        out[i + p] += v
                polys.append(out)
            return sum(v * comb(n - i, k + 1) for i, v in polys[k].items() if i <= n)

        assert step(iv, n - 1, k) < 0 < step(iv, n, k)
    print("10 adjacent row-switch pairs checked")


def check_double():
    def test(n, k):
        b = [
            sum(
                comb(u - v, v) * comb(n - 1 - u + v, j)
                for u in (j, j - 1)
                for v in range(u // 2 + 1)
            )
            for j in range(k + 2)
        ]

        def r(j):
            return sum(b[i] * b[j - i] for i in range(j + 1))

        return k * r(k) ** 2 - (k + 1) * r(k - 1) * r(k + 1)

    for k, n in [(7, 246127), (9, 178726)]:
        assert test(n - 1, k) > 0 > test(n, k)
    print("Two equal type II strings: signs checked at k=7,9")


def check_parity():
    count = 0
    for u, v, constant in [(0, 0, Q(4, 3)), (0, 1, Q(5, 4)), (1, 1, Q(6, 5))]:
        for n in range(1, 41):
            a = [comb(n, 2 * i + u) for i in range((n - u) // 2 + 1)]
            p = [Q(0)] + [Q(x, y) for x, y in pairwise(a)]
            s = [Q(y, x) for x, y in pairwise(a)] + [Q(0)]
            assert all(
                x + z >= 2 * y for seq in (p, s) for x, y, z in zip(seq, seq[1:], seq[2:])
            )
            for m in range(1, 41):
                h = [
                    sum(comb(n, 2 * i + u) * comb(m, 2 * (j - i) + v) for i in range(j + 1))
                    for j in range(3)
                ]
                if h[1]:
                    assert 2 * (1 - Q(h[0] * h[2], h[1] ** 2)) > constant
                    count += 1
    assert count == 4793
    print("Parity input convexity and first-column bounds checked:", count)


def check_tp():
    # type I. positions: n=p,...,p+2 and k=0,1,2
    for p in range(3, 11):
        data = dict(rows(["10", "0" + "1" * (p + 1)], max(7, p + 2)))
        assert [data[2 * k + 1][k] for k in range(4)] == [1] * 4
        a, b, c = [
            [Q(data[n][j], comb(2 * n - 1, j)) for j in range(3)] for n in range(p, p + 3)
        ]
        det = sum(
            a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
            for i in range(3)
        )
        assert (det < 0) == (p >= 6)
        if p == 6:
            assert det == Q(-413, 10725)
    print("Type I onset and selected third minors at unit weight checked")


def check_replacement():
    # Enumerate literally, including overlaps, distinguishing (N_01,J).
    for n in range(1, 18):
        diff = defaultdict(int)
        tables = [defaultdict(int), defaultdict(int)]
        for digits in product("01", repeat=n - 1):
            word = "".join(digits) + "1"

            def occurrences(pattern, word=word):
                return sum(
                    word.startswith(pattern, i) for i in range(len(word) - len(pattern) + 1)
                )

            k = occurrences("01")
            j = sum(occurrences(p) for p in ("0111", "01001", "000101", "001100"))
            target_hits = occurrences("100")
            tables[0][k, j] += 1
            tables[1][k, target_hits] += 1
            diff[k, j] += 1
            diff[k, target_hits] -= 1
        delta = {(k, j): c for (k, j), c in diff.items() if c}
        if n <= 11:
            assert not delta
        if n == 12:
            assert {j: c for (k, j), c in delta.items() if k == 4} == {0: -1, 1: 3, 2: -3, 3: 1}
            assert [t[4, 0] for t in tables] == [104, 105]
        totals = defaultdict(int)
        for (k, j), c in delta.items():
            for power in range(3):
                totals[k, power] += c * j**power
        assert not any(totals.values())
    print("Replacement up to n=17: moments 0,1,2 and n=12 witness checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled for these checks.")
    check_quartic()
    check_one_sided()
    check_triples()
    check_fib()
    check_hermite()
    check_switches()
    check_double()
    check_parity()
    check_tp()
    check_replacement()
