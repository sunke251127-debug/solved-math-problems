"""Check a pair of finite word-length tables for the two-interval problem.

Usage: python3 -B -E -S alternation.py P K M N [--upper U] [--details]

P and K are the minimum pattern parameter and minimum center score.
Failures use n <= M and successes must pass n <= N. The default U=M
is the diagonal criterion. A result concerns this finite pair only.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction

from finite import CASES, mass, poly, row
from interval_roots import Root, between, intersect, positive, trim


@dataclass(frozen=True)
class Source:
    n: int
    p: int
    k: int
    direction: str


@dataclass(frozen=True)
class Gap:
    """A connected open interval of failures with one shortest witness."""
    left: object
    right: object
    source: Source
    witness: tuple


def combine(a, x, b, y):
    """Return a*x + b*y for integer polynomials x and y."""
    out = [0] * max(len(x), len(y))
    for i, c in enumerate(x):
        out[i] = a * c
    for i, c in enumerate(y):
        out[i] += b * c
    return trim(out)


def limit(P, n):
    """Upper bound from the neighbor and the first possible extra hit."""
    if P == 1:
        return max(0, 2*n//3 - 1)
    return max(0, min(n//2 - 1, (n+4-P)//2))


def observations(n, P=1, K=1):
    """Return squared center mass and cleared gap, once per observation.

    Scores one and two are always strict (Lean/LowScores.md).
    This changes only the first center. Keep the original K for
    the reference and keep the score-two neighbor at k=3.
    Only scores with three supported terms can fail. For p>=2 the
    upper neighbor needs n>=2(k+1). For p=1 it needs 2n>=3(k+1).
    For p>=2 and 2k+p>n+4, all three counts equal their zero-weight
    values. A positive-weight row vanishes exactly when all coefficients vanish.
    """
    first = max(K, 3)
    for p in range(P, n - 1):
        last = limit(p, n)
        if first > last:
            continue
        for label, (e, shift, degree) in zip(("IV", "III", "II", "I"), CASES):
            def count(i):
                return trim(row(i + shift, i + degree, n - e, p, e))

            before, center = count(first - 1), count(first)
            for k in range(first, last + 1):
                after = count(k + 1)
                if before and center and after:
                    sq = poly(center, center)
                    cross = poly(before, after)
                    gap = combine(k + 1, sq, -(k + 1), cross)
                    yield Source(n, p, k, label), sq, gap
                before, center = center, after


def flat_test(K, sq, gap):
    """Strictly positive iff G < Q_K."""
    return combine(K + 1, sq, -(K + 2), gap)


def odd_test(P, j, sq, gap):
    """Strictly positive iff G < O_j. Here h(z) = P^j C_j(z/P^2)."""
    h = mass(j, P, 0)
    base = flat_test(j, sq, gap)
    return combine(1, poly(base, poly(h, h)), -(j + 1)**2, [0]*j + sq)


def tests(P, K, n):
    """Compare every possible failure with both branches of the reference."""
    j = K + (K % 2 == 0)
    for source, sq, gap in observations(n, P, K):
        flat = flat_test(K, sq, gap)
        if flat and max(flat) > 0:
            odd = odd_test(P, j, sq, gap)
            if odd and max(odd) > 0:
                yield source, flat, odd


def failures(P, K, n, upper):
    # Both branches must be strictly beaten. The unit interval always passes.
    # Work slightly past U to distinguish a failure at U from a return at U.
    for source, flat, odd in tests(P, K, n):
        a = positive(flat, 1, upper + 1)
        if not a:
            continue
        b = positive(odd, 1, upper + 1)
        for left, right in intersect(a, b):
            if left < upper:
                yield Gap(left, right, source, (left, right))


def merge(gaps):
    out = []
    for gap in sorted(gaps, key=lambda g: g.left):
        if not out or out[-1].right <= gap.left:
            # The two open intervals may touch at a passing singleton.
            out.append(gap)
        else:
            prev = out.pop()
            keep = prev if prev.source.n <= gap.source.n else gap
            out.append(Gap(prev.left, max(prev.right, gap.right), keep.source, keep.witness))
    return out


def scan(P, K, N, upper):
    """Return the open components at each successive length bound."""
    if P < 1 or K < 1 or N < 0 or upper < 0:
        raise ValueError("P,K must be positive and N,U nonnegative")
    gaps = []
    yield 0, gaps
    for n in range(1, N + 1):
        if n >= P + 2 and n >= K and upper > 1:
            gaps = merge([*gaps, *failures(P, K, n, upper)])
        yield n, gaps


def marks(gaps, M, upper):
    """Returns through U preceded by a component containing an M-failure."""
    return [g for g in gaps if g.right <= upper and g.source.n <= M]


def describe(endpoint, places=12):
    if not isinstance(endpoint, Root):
        return str(endpoint)
    scale = 10**places
    while (endpoint.hi - endpoint.lo)*scale > 1:
        endpoint.refine()
    if endpoint.lo == endpoint.hi:
        return str(endpoint.lo)
    a = (endpoint.lo * scale).__floor__()
    b = (endpoint.hi * scale).__ceil__()
    return f"[{a}/{scale},{b}/{scale}]"


def check(P, K, M, N, upper):
    if N < M or M < 0:
        raise ValueError("require 0 <= M <= N")
    first = None
    for n, gaps in scan(P, K, N, upper):
        if n >= M and first is None and len(marks(gaps, M, upper)) <= 1:
            first = n
    return first, gaps, marks(gaps, M, upper)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("P", "K", "M", "N"):
        parser.add_argument(name, type=int)
    parser.add_argument("--upper", type=Fraction, help="nonnegative rational horizon, default M")
    parser.add_argument("--details", action="store_true", help="print each gap, endpoint and one witness")
    args = parser.parse_args()
    U = Fraction(args.M) if args.upper is None else args.upper
    try:
        first, gaps, selected = check(args.P, args.K, args.M, args.N, U)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"P={args.P} K={args.K} M={args.M} N={args.N} U={U}")
    print(f"{len(gaps)} failure components meet [0,U], {len(selected)} marked returns")
    if args.details:
        for g in gaps:
            a, b = g.witness
            q = between(a, min(U, b))
            s = g.source
            right = describe(g.right) if g.right <= U else "past U"
            kind = "marked return" if g in selected else "unmarked"
            print(f"gap from {describe(g.left)} to {right} ({kind})")
            print(f"  failure at {q}, direction {s.direction}, "
                  f"p={s.p}, n={s.n}, k={s.k}")
    if first is None:
        print("Mixed alternation survives this finite test. Larger N may remove it.")
    else:
        print(f"No mixed alternation. First clearing length for this M,U is {first}.")
    print("This calculation tests one finite pair only.")


if __name__ == "__main__":
    main()
