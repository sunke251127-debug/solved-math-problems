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


if __name__ == "__main__":
    assert __debug__
    words()
    signs()
    lengths()
