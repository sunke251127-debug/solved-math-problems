"""Test third_score.py against literal words and a separate counting formula."""

from fractions import Fraction as F

import third_score as third
from check_alternation import brute, counts, reference
from finite import horner, row


def direct(P, n, z):
    """Generic tiling formula for the literal gap, independent of the quintic."""
    a, b, c = (horner(row(k, k+1, n, P, 0), z) for k in (2, 3, 4))
    assert (a, b, c) == third.counts(P, n, z) and b > 0
    return 4*(1 - F(a*c, b*b))


def words():
    sample = [F(0), F(1, 3), F(1), F(5), F(14), F(101, 2), F(3000)]
    checks = 0
    for p, n in [(1, 8), (1, 10), (1, 11), (1, 12), (2, 18)]:
        for split in range(1, p+2):
            data = brute(p, n, "IV", split)
            for z in sample:
                b = counts(data, z, n)
                assert tuple(b[2:5]) == third.counts(p, n, z)
                assert direct(p, n, z) == 4*(1-b[2]*b[4]/b[3]**2)
                checks += 1

    # At a III failure the much shorter length-eight IV word already fails.
    for n in range(6, 14):
        data = brute(1, n, "III", 1)
        for z in sample + [F(10**6)]:
            b = counts(data, z, n)
            if b[3] == 0:
                continue
            g = 4*(1-b[2]*b[4]/b[3]**2)
            for K in (2, 3):
                if g <= reference(1, K, z):
                    assert 10 <= n <= 12 and z > 14 and third.first_failure(1, K, z) == 8
                checks += 1
    print(f"{checks} literal word checks of the exceptional directions.")


def signs():
    total = 0
    for P, start in third.FIRST.items():
        last = None
        for n in range(start, start+27):
            lo, hi = third.length_cut(P, n)
            assert 0 <= hi-lo <= F(1, 10**18)
            assert last is None or hi < last
            last = lo
            for z in (F(0), F(1), F(7, 3), F(111), F(7000), lo, hi):
                gap = direct(P, n, z)
                val = third.comparison(P, n, z)
                for K in (2, 3):
                    D = reference(P, K, z)
                    assert (gap < D) == (val < 0)
                    assert (gap == D) == (val == 0)
                    first = third.first_failure(P, K, z)
                    assert (gap < D) == (first is not None and first <= n)
                    total += 1
            assert third.comparison(P, n, lo) >= 0 >= third.comparison(P, n, hi)
    assert third.bracket(lambda z: 3-z, 2) == (3, 3)
    print(f"{total} length tests including both sides of 54 isolated quintic roots.")


def lengths():
    for P in (1, 2, 3, 17):
        for K in (1, 2, 3):
            if K == 1 or P >= 3:
                assert third.first_failure(P, K, F(10**40)) is None
    for P, z, n in [
        (1, F(5), 27), (2, F(50), 157), (1, F(14), 8), (2, F(3000), 18),
        (1, F(4413436023838113249, 10**18), 19766416387819171188),
        (2, F(45695533723655195862, 10**18), 9788372796582397401210),
    ]:
        for K in (2, 3):
            if n > 10**10:
                assert third.first_failure(P, K, z-F(1, 10**18)) is None
            assert third.first_failure(P, K, z) == n
            D = reference(P, K, z)
            if n > third.FIRST[P]:
                assert direct(P, n-1, z) >= D
            assert direct(P, n, z) < D and direct(P, n+1, z) < D
    for P, K, z in [(0, 1, 1), (2, 0, 3), (2, 4, 3), (1, 2, -1), (2, 2, 1.5)]:
        try:
            third.first_failure(P, K, z)
        except (TypeError, ValueError):
            continue
        raise AssertionError((P, K, z))
    print("The first failing lengths agree with both limiting brackets and the Lean examples.")


def minima():
    """Compare all supported directions with the claimed infimum on a finite grid."""
    from finite import CASES

    samples = [F(0), F(1, 3), F(9, 2), F(5), F(14), F(50), F(500), F(10**4)]
    requests = [(P, K, z, third.solve(P, K, z))
                for P in (1, 2, 3) for K in (1, 2, 3) for z in samples]
    for P, K, z, ans in requests:
        if ans.first_failure is None:
            assert not ans.minimizing_lengths and ans.infimum == reference(P, K, z)
        else:
            assert ans.infimum < reference(P, K, z)
            assert all(direct(P, m, z) == ans.infimum for m in ans.minimizing_lengths)

    checked = 0
    for n in range(1, 38):
        for p in range(1, 6):
            for label, (e, shift, degree) in zip(("IV", "III", "II", "I"), CASES):
                polys = [row(k+shift, k+degree, n-e, p, e) for k in range(5)]
                grid = {z: [horner(poly, z) for poly in polys] for z in samples}
                for P, K, z, ans in requests:
                    if P > p:
                        continue
                    b = grid[z]
                    for k in range(K, 4):
                        if not b[k]:
                            continue
                        g = (k+1)*(1 - F(b[k-1]*b[k+1], b[k]**2))
                        assert g >= ans.infimum
                        wins = (p == P and label == "IV" and k == 3 and
                                n in ans.minimizing_lengths)
                        assert (g == ans.infimum) == wins
                        checked += 1
    print(f"{checked:,} checks of the restricted infimum and every optimizer on the grid.")


def pairs():
    checked = 0
    for P, first in third.FIRST.items():
        for n in [*range(first, first+32), 1000, 10**6, 10**18]:
            for m in range(2*n-9, 2*n):
                ok = m >= third.PIVOT[P] and P+3 <= 2*n-m <= P+5
                if not ok:
                    try:
                        third.realize(P, 2, n, m)
                    except ValueError:
                        continue
                    raise AssertionError((P, n, m))
                z = third.realize(P, 2, n, m)
                for K in (2, 3):
                    ans = third.solve(P, K, z)
                    assert ans.first_failure == n and ans.minimizing_lengths == (m,)
                    assert ans.infimum == direct(P, m, z) < reference(P, K, z)
                    if n > first:
                        assert direct(P, n-1, z) > reference(P, K, z)
                    assert direct(P, n, z) < reference(P, K, z)
                    assert direct(P, m-1, z) > ans.infimum < direct(P, m+1, z)
                    checked += 1
    for P, start in third.PIVOT.items():
        for m in range(start, start+24):
            lo, hi = third.switch(P, m)
            assert 0 <= hi-lo <= F(1, 10**18)
            assert direct(P, m, lo) >= direct(P, m+1, lo)
            assert direct(P, m, hi) <= direct(P, m+1, hi)
            assert m+1 in third.solve(P, 3, lo).minimizing_lengths
            assert m in third.solve(P, 2, hi).minimizing_lengths
    print(f"{checked} inverse checks through first length 10^18 and 48 switch brackets.")


def exact_examples():
    for P, z, n, m in [
        (1, F(5), 27, 48), (1, F(319, 64), 27, 49), (1, F(637, 128), 27, 50),
        (2, F(3201, 64), 157, 307), (2, F(50), 157, 308), (2, F(12797, 256), 157, 309),
        (1, F(4413436023838113249, 10**18), 19766416387819171188, 39532832775638342371),
        (2, F(45695533723655195862, 10**18), 9788372796582397401210, 19576745593164794802414),
    ]:
        for K in (2, 3):
            assert third.solve(P, K, z) == (n, (m,), direct(P, m, z))
    assert third.solve(1, 2, 5).infimum == F(-375039536, 148997365)
    assert third.solve(2, 3, 50).infimum == F(-7107005582482470464, 841361655041362499)
    print("All eight Lean examples and both exact minimum values agree.")


if __name__ == "__main__":
    assert __debug__
    words()
    signs()
    lengths()
    minima()
    pairs()
    exact_examples()
