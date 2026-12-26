"""Exact optima and first failures for K <= k <= J and all p >= P.

    python3 -B -E -S score_band.py 2 4 7 35
    python3 -B -E -S score_band.py 1 2 3 637/128 --json

J must include the first odd score at or above K. No pattern or word
length input is needed. The answer concerns the specified score band.
See ../Lean/IntegerSearch.md for the proof and the two search methods.
"""

import argparse
from fractions import Fraction
import json
from math import ceil, comb
from typing import NamedTuple

from verify_envelope_minimum import TAGS, atoms, blocks, count, differences, extrema


class Center(NamedTuple):
    tag: str
    p: int
    k: int
    n: int


class Bound(NamedTuple):
    tag: str
    k: int
    cutoff: int
    method: str


class Result(NamedTuple):
    reference: Fraction
    minimum: Fraction
    first: tuple[Center, ...]
    winners: tuple[Center, ...]
    bounds: tuple[Bound, ...]
    columns: int


def reference(P, K, z):
    j = K + (K % 2 == 0)
    x = Fraction(z, P*P)
    a, b = Fraction(1), Fraction(1)
    for _ in range(j):
        a, b = b, b + x*a
    odd = Fraction(j+1, j+2) * (1 - (j+1)*x**j/a**2)
    return min(Fraction(K+1, K+2), odd)


def determinant(k, D, left, mid, right):
    """Integer numerator of (G-D)*mid^2. Row denominators cancel."""
    scale = (k+1)*D.denominator
    return (scale-D.numerator)*mid**2 - scale*left*right


def newton_positive(value, deg):
    """Certify strict positivity on N^2 given total degree at most deg.

    Interpolate in the basis binom(x,i) binom(y,j) on x+y <= deg.
    The jth forward difference in y has x-degree <= deg-j.
    """
    cols = [[] for _ in range(deg+1)]
    for x in range(deg+1):
        row = [value(x, y) for y in range(deg+1-x)]
        for col in cols[:len(row)]:
            col.append(row[0])
            row = [b-a for a, b in zip(row, row[1:])]
    return cols[0][0] > 0 and all(min(differences(col)) >= 0 for col in cols)


def tail(tag, k, z, D, R):
    """Prove G > D simultaneously for p >= 2R-2 and every supported n.

    Write n = edge + u*p + v. For 1 <= u < k+1+shift use v < p.
    The final u has no upper bound on v. Earlier words are too short
    to contain the extra pattern. Atoms have threshold edge + b*p;
    only b <= u can contribute, with a nonnegative binomial top.
    """
    if R < 2:
        raise ValueError("the tail parameter R must be at least two")
    edge, shift, extra = TAGS[tag]
    deg = 4*k + 2*(shift+extra)
    kernels = [[(c, (t-edge)//R, d) for c, t, d in atoms(tag, R, j, z)]
               for j in (k-1, k, k+1)]

    def test(u, p, v):
        rows = (sum(c*comb((u-b)*p+v, d) for c, b, d in row if b <= u)
                for row in kernels)
        return determinant(k, D, *rows)

    for u in range(1, k+1+shift):
        # At fixed p, the two ranges are [0,p-R] and [R-1,p-1].
        # They cover [0,p-1] in integers as soon as p >= 2R-2.
        for a in (0, R-1):
            if not newton_positive(lambda x, y: test(u, R+x+y, a+x), deg):
                return False
    return newton_positive(lambda x, y: test(k+1+shift, R+x, y), deg)


def pattern_bound(tag, P, k, z, D, sieve=True):
    """Unconditional finite fallback plus optional integer certificates."""
    limit = max(5, ceil(32*(k+3)**2*z))
    R = 2*k+1
    if sieve and P < limit:
        while 2*R-2 < limit:
            if tail(tag, k, z, D, R):
                return Bound(tag, k, 2*R-2, "Newton")
            R *= 2
    return Bound(tag, k, limit, "long-pattern")


def first_failure(tag, p, k, z, D):
    """Least failing length in one column, or None if the column passes."""
    edge, shift, extra = TAGS[tag]
    start = ((3*k + edge + shift + 2*extra + 1)//2 if p == 1 else 2*k + shift + extra)
    kernels = [atoms(tag, p, j, z) for j in (k-1, k, k+1)]
    cuts = sorted({start} | {t+d for row in kernels for _, t, d in row if t+d > start})
    degree = 4*k + 2*(shift+extra)

    def value(n):
        a, b, c = (count(row, n) for row in kernels)
        if b <= 0:
            raise ArithmeticError("unexpected zero inside positive support")
        return determinant(k, D, a, b, c)

    for lo, stop in zip(cuts, cuts[1:]+[None]):
        if stop is not None and stop-lo <= degree+1:
            for n in range(lo, stop):
                if value(n) < 0:
                    return n
            continue
        data = [value(lo+i) for i in range(degree+1)]
        last = None if stop is None else stop-lo-1
        for a, _, sign in blocks(differences(data), last):
            if sign < 0:
                return lo+a
    return None


def solve(P, K, J, z, *, sieve=True):
    """Each listed center represents all p+1 splits. No floats accepted."""
    if any(type(t) is not int or t < 1 for t in (P, K, J)) or J < K+(K % 2 == 0):
        raise ValueError("P, K, J must be positive integers with the first odd score in [K,J]")
    if type(z) not in (int, Fraction) or z < 0:
        raise ValueError("use a nonnegative integer or Fraction for z")
    z = Fraction(z)
    D = reference(P, K, z)
    # Strictness on [0,1], and for the first two scores at every weight.
    if z <= 1 or J < 3:
        return Result(D, D, (), (), (), 0)
    best, first, winners, bounds, columns = D, [], [], [], 0
    for k in range(max(3, K), J+1):
        for tag in TAGS:
            bound = pattern_bound(tag, P, k, z, D, sieve)
            bounds.append(bound)
            for p in range(P, bound.cutoff):
                columns += 1
                val, spans = extrema(tag, p, k, z)
                if val < D:
                    n = first_failure(tag, p, k, z, D)
                    if n is None:
                        raise ArithmeticError("no witness below the reference")
                    if not first or n < first[0].n:
                        first.clear()
                    if not first or first[0].n == n:
                        first.append(Center(tag, p, k, n))
                if val > best:
                    continue
                if val < best:
                    best = val
                    winners.clear()
                for lo, hi in spans:
                    if hi is None:
                        raise ArithmeticError("a constant tail cannot attain this lower bound")
                    winners.extend(Center(tag, p, k, n) for n in range(lo, hi+1))
    if best < D and (not first or not winners):
        raise ArithmeticError("a strict improvement must be attained")
    return Result(D, best, tuple(sorted(first)), tuple(sorted(winners)), tuple(bounds), columns)


def report(P, K, J, z, answer):
    return {
        "band": {"P": P, "K": K, "J": J, "z": str(z)},
        "reference": str(answer.reference),
        "infimum": str(answer.minimum),
        "valid_in_band": answer.reference == answer.minimum,
        "first_failures": [c._asdict() for c in answer.first],
        "optimizers": [c._asdict() for c in answer.winners],
        "split_rule": "Each center represents all a,b >= 1 with a+b=p+2.",
        "columns_searched": answer.columns,
        "excluded_from_p": [b._asdict() for b in answer.bounds],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("P", "K", "J"):
        parser.add_argument(name, type=int)
    parser.add_argument("z", type=Fraction, help="integer, fraction or terminating decimal")
    parser.add_argument("--json", action="store_true", help="include every certified pattern cutoff")
    args = parser.parse_args()
    try:
        ans = solve(args.P, args.K, args.J, args.z)
    except ValueError as exc:
        parser.error(str(exc))
    if args.json:
        print(json.dumps(report(args.P, args.K, args.J, args.z, ans), indent=2))
        return
    print(f"All p >= {args.P}, {args.K} <= k <= {args.J}, z = {args.z}")
    print(f"Reference  {ans.reference}")
    print(f"Infimum    {ans.minimum}")
    if ans.first:
        print("Strict failure bounds the full infimum from above.")
    else:
        print("The reference holds in the selected score band.")
    for label, items, empty in (("First failures", ans.first, "none"),
                                ("Optimizers", ans.winners, "limit only")):
        if not items:
            print(f"{label}  {empty}")
        else:
            print(label)
            for c in items:
                print(f"  {c.tag}  p={c.p}  k={c.k}  n={c.n}  ({c.p+1} splits)")
    print(f"Checked {ans.columns} columns individually. Use --json for the cutoffs.")


if __name__ == "__main__":
    main()
