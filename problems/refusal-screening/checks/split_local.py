"""Integer certificates for the local inequalities of the split graph theorem.

Use Python 3.10 or later. No solver, random choices or third-party library.
All rational comparisons are exact, including the tests before pruning.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache


def R(t, s):
    k = max(1, (2 * s + 7 - t) // 4)
    return t + k + (s + 2 - k) * (t * k + t * (t - 1) // 2)


def primary(t, b, ell, kind):
    # The primary probability is 2*num / (t*a*den), a = 2H.
    h = t + b
    a = t - 1 + 2 * (b + ell)
    den = h * (h - 1)
    if kind == 0:
        return den + 2 * ell * h + ell * (ell - 1), den
    return (den + ell * h + ell * (ell - 1)) * (a - 2) + ell * h * (h + ell - 2), den * (a - 2)


def bound(t, b, ell, kind, s=None):
    """Both r ranges reduced to their endpoints. None uses the envelope.
    Return True only if the comparison is strict outside r=v=0.
    """
    h = t + b
    z = t - 1 + 2 * b
    a = z + 2 * ell
    num, den = primary(t, b, ell, kind)
    p = t - 2 + kind
    if s is None:
        # 2tZ > y / f at s0. Drop the whole baseline above the price.
        s = max((t + 1) // 2, b - 1)
        y, f = t * (2 * s + t + 2) ** 2, 8
        u, v = 2 * y * (num * z - den * a), f * a * den * z
    else:
        y, f = 2 * R(t, s) - t - 1, 1
        u, v = 2 * (y * num - (t * (s + 2 - b) + 1) * a * den), a * den
    if u > (2 + kind) * p * v:
        return True
    K = t + s
    # Unit prices I(K), X(K). For the first endpoint take max of
    # ell/(p+1-ell) and p-(p-ell)I(K), and likewise for the second.
    g = f * (a + 2 * K) * (h + ell - 2 + K)
    d, e = p * g - (p - ell) * y, g
    if d * (p + 1 - ell) < ell * e:
        d, e = ell, p + 1 - ell
    if not kind:
        if u * e > 2 * d * v:
            return True
        return ell == 0 and u == 0 and y > g
    j = f * (a + 2 * K) * (a + 2 * K - 2)
    x, w = 2 * p * j - 2 * (p - ell) * y, j
    if x * (p + 1 - ell) < 2 * ell * w:
        x, w = 2 * ell, p + 1 - ell
    if u * e * w > v * (d * w + x * e):
        return True
    return ell == 0 and u == 0 and y > g and y > j


def coarse(lo, hi):
    stats = Counter()
    pending = defaultdict(list)
    for t in range(lo, hi + 1):
        smin, smax = (t + 1) // 2, (9 * t + 3) // 4
        for kind in (0, 1):
            for b in range(1, smax + 2):
                for ell in range(t - 1 + kind):
                    stats["envelopes"] += 1
                    if bound(t, b, ell, kind):
                        continue
                    for s in range(max(smin, b - 1), smax + 1):
                        stats["prices"] += 1
                        if not bound(t, b, ell, kind, s):
                            pending[t, s].append((b, ell, kind))
                            stats["pending"] += 1
    print(lo, hi, dict(stats), flush=True)
    return pending, stats


@lru_cache(maxsize=5000)
def unit(t, s, b, ell, kind):
    y = 2 * R(t, s) - t - 1
    a = t - 1 + 2 * (b + ell)
    n, den = primary(t, b, ell, kind)
    base = Fraction(2 * y * n, a * den) - 2 * (t * (s + 2 - b) + 1)

    def I(q):
        return Fraction(y, (a + 2 * q) * (t + b + ell - 2 + q))

    def X(q):
        return Fraction(2 * y, (a + 2 * q) * (a + 2 * q - 2))

    return base, I, X if kind else I


def edge(t, s, b, ell, k):
    """True gives strict payment whenever r+v>0. Otherwise check whole rows."""

    base, I, X = unit(t, s, b, ell, k)
    K = t + s
    if not k:
        # Give I(K-1) to every extra event, maximize the convex cost.
        a = t - 2
        high = 2 * (a - ell) * I(K - 1) - a
        return (ell == 0 and high > 0) or min(
            base + high, base - 2 * Fraction(ell, t - ell)
        ) > 0
    delta = R(t, s) - R(t - 1, s) - 1
    # Removing the two endpoints implies d+D >= need.
    need = (delta - b + s) // (s + 1) + 1
    a, beta = I(K - 1), X(K - 1)
    # Cover the r interval by convexity at its endpoints where possible.
    for D in range(1, t - ell + 1):
        v = t - D
        right = base + (v - ell) * beta - Fraction(2 * v, D)
        if (
            right + min(-Fraction(ell, t - 1 - ell + b), (t - 1 - ell) * a - Fraction(t - 1, b))
            > 0
        ):
            continue
        for r in range(ell, t):
            if r == v == 0:
                continue
            n = t - 1 - r
            d = max(n + b, need - D)
            if d > n + b + ell:
                continue
            left = right + (r - ell) * a
            if left > Fraction(r, d):
                continue
            # Without a leaf the worst price occurs at the least possible d.
            if D > 1:
                val = left - Fraction(r, d)
                if r > v:
                    val += (r - v) * (I(K - D) - a)
                if v > r:
                    val += (v - r) * (X(K - d) - beta)
                if val <= 0:
                    return False
            else:
                # The leaf calculation uses the summed deletion inequality.
                # Replace the number of leaves by its upper bound b here.
                for d0 in range(d, n + b + ell + 1):
                    z = d0 - n - b
                    rest = d0 * (K + 1 - d0) + b - delta - z
                    if rest < 0 or d0 * (s + 2 - b) + b < delta:
                        continue
                    val = left - Fraction(r, d0)
                    if n:
                        val += n * (X(min(K - d0, Fraction(rest, n))) - beta)
                    if val <= 0:
                        return False
    return True


def row_values(t, s, M):
    """One half per internal incidence and the full exterior row. M=max B."""
    K = t + s
    delta = R(t, s) - R(t - 1, s) - 1
    for r in range(t):
        n = t - 1 - r
        for B in range(1, min(M, K - n) + 1):
            d = n + B
            # internal: optimize the other endpoint on its full interval.
            inner = None
            if n:
                for b in range(max(1, B - r), s + 2):
                    for ell in range(max(0, B - b), r + 1):
                        base, I, _ = unit(t, s, b, ell, 0)
                        rate = I(M)
                        w = (
                            base
                            + (r - ell) * rate
                            - Fraction(r, d)
                            + min(
                                -Fraction(ell, t - ell),
                                (t - 2 - ell) * rate - Fraction(t - 2, 2),
                            )
                        )
                        if inner is None or w < inner:
                            inner = w
                if inner is None:
                    continue
            # c is the minimum exterior b in this row, z=B-c.
            # At least z non-leaves have an extra event with q_j <= r-z.
            for c in range(max(1, B - r), min(B, s + 1) + 1):
                z = B - c
                for L in range(c + 1):
                    room = d * (K + 1 - d) + L - delta - z
                    if L and (L + d * (s + 2 - c) < delta or room < 0):
                        continue
                    leaf, other, marked = [], [], []
                    for b in range(c, min(B, s + 1) + 1):
                        for ell in range(B - b, r + 1):
                            base, I, X = unit(t, s, b, ell, 1)
                            p = base - Fraction(r, d) + (r - ell) * I(M)
                            # The n internal neighbours of i have mean q <= room/n.
                            if L and b == c:
                                a = p - 2 * (t - 1) + (r - ell) * X(M)
                                if n:
                                    a += n * X(min(M, Fraction(room, n)))
                                leaf.append(a)
                            if B == L or b <= L:
                                continue
                            for D in range(2, t - ell + 1):
                                if (d + D - 1) * (s + 1) + L + 1 < delta:
                                    continue
                                v = t - D
                                f = p + (v - ell) * X(M) - Fraction(2 * v, D)
                                more = I(M - 1) - I(M)
                                other.append(f + max(0, r - v) * more)
                                if z and r > ell:
                                    marked.append(
                                        f
                                        + max(0, r - v - 1) * more
                                        + I(min(M - 1, r - z))
                                        - I(M)
                                    )
                    if (L and not leaf) or (z and not marked) or (c > L and not other):
                        continue
                    w = (
                        (Fraction(n, 2) * inner if n else 0)
                        + L * min(leaf, default=0)
                        + z * min(marked, default=0)
                        + (c - L) * min(other, default=0)
                    )
                    yield w, B, r


def area(t, s, counts):
    """Choose an actual row of maximum exterior size, then a missing pair."""
    num = 0
    for M in range(1, t + s + 1):
        rows = list(row_values(t, s, M))
        num += len(rows)
        for opt in (False, True):
            large = [w for w, B, r in rows if B == M and bool(r) == opt]
            miss = [w for w, B, r in rows if r]
            if not large or not miss:
                continue
            m = min(rows)[0]
            total = min(large) + (t - 2) * m + (m if opt else min(miss))
            if total <= 0:
                raise ArithmeticError((t, s, M, opt, total, min(large), min(miss), m))
            yield total
    counts[t] += num


def main():
    bad = []
    totals = []
    counts = Counter()
    pending, stats = coarse(4, 79)
    for (t, s), states in sorted(pending.items()):
        if any(not edge(t, s, b, ell, k) for b, ell, k in states):
            bad.append((t, s))
            totals.extend(area(t, s, counts))
    print("Whole-row budgets:", len(bad), bad)
    print("Row counts:", dict(counts), sum(counts.values()))
    print("Global comparisons:", len(totals), "minimum margin:", min(totals))

    expected = (
        [(4, s) for s in range(2, 10)]
        + [(5, s) for s in range(3, 13)]
        + [(6, 3), (6, 4), (7, 4)]
    )
    if (
        stats != {"envelopes": 755079, "prices": 615457, "pending": 8758}
        or bad != expected
        or counts != {4: 4656, 5: 13868, 6: 1232, 7: 1050}
        or len(totals) != 361
        or min(totals) != Fraction(7, 88)
    ):
        raise ArithmeticError("Unexpected coverage or margin")
    print("All finite local comparisons passed.")


if __name__ == "__main__":
    main()
