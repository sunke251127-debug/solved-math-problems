"""Exact bounds for overlapping two-run patterns. See envelope-low.md.

Examples:
    python3 sharp_bound.py 2 2 1
    python3 sharp_bound.py 1 3 4.41343602383812
    python3 sharp_bound.py 1 3 6 --columns
    python3 sharp_bound.py 1 2 1.5 --target 1/8
    python3 sharp_bound.py 1 2 --threshold 0

P is the minimum extra length minus two. K is the score cutoff.
All arguments use exact integers, decimals or fractions. The threshold
command uses a rational enclosure if the root is not on the decimal grid.
"""

from argparse import ArgumentParser, ArgumentTypeError
from fractions import Fraction

from verify_envelope_minimum import extrema

LIMIT = Fraction(9, 2)
LOW = Fraction(1, 8)
GRID = 10**14


def column_candidates(p, k, z):
    """Sharp for the fixed-column limits at every nonnegative weight."""
    z = Fraction(z)
    if min(p, k) < 1 or z < 0:
        raise ValueError("Require P,K >= 1 and z >= 0")
    j = k if k % 2 else k+1
    a, b = Fraction(1), Fraction(p)
    for _ in range(1, j):
        a, b = b, p*b+z*a
    return Fraction(k+1, k+2), Fraction(j+1, j+2)*(1-(j+1)*z**j/b**2)


def sharp(p, k, z):
    """Global infimum, then closed intervals of minimizing word lengths."""
    z = Fraction(z)
    bound = min(column_candidates(p, k, z))
    if z <= 1:
        return bound, []
    if p == 1 and k in (2, 3) and Fraction(22, 5) <= z <= LIMIT:
        # The separation theorem leaves just this single column.
        return extrema("IV", 1, 3, z)
    if z <= LIMIT and bound <= LOW:
        return bound, []
    raise ValueError("Exact global values are implemented for z <= 1 and for "
                     "z <= 9/2 with column bound <= 1/8. Try --target or --columns.")


def strict(p, k, z, target):
    """True iff all finite positions have gap > target in a proved range."""
    z, target = Fraction(z), Fraction(target)
    bound = min(column_candidates(p, k, z))
    if target > bound:
        return False  # strict counterexamples at every sufficiently large length
    if z <= LIMIT and 0 <= target <= LOW:
        return True
    if z <= LIMIT and target < 0 and bound >= 0:
        return True
    value, lengths = sharp(p, k, z)
    return target < value or (target == value and not lengths)


def threshold(p, k, target):
    """Enclose the odd-column root. It is sharp for finite words if <= 9/2."""
    target = Fraction(target)
    if min(p, k) < 1 or not 0 <= target <= LOW:
        raise ValueError("Require P,K >= 1 and a threshold target in [0,1/8]")
    if k == 1:
        root = p*p*(2-3*target)/4
        return root, root

    def difference(i):
        return column_candidates(p, k, Fraction(i, GRID))[1]-target

    left, right = 0, GRID
    while difference(right) > 0:
        right *= 2
    while right-left > 1:
        mid = (left+right)//2
        if difference(mid) > 0:
            left = mid
        else:
            right = mid
    hi = Fraction(right, GRID)
    return (hi if difference(right) == 0 else Fraction(left, GRID)), hi


def _rational(text):
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise ArgumentTypeError("Use an integer, decimal or fraction such as 3/5") from exc


def decimal(q):
    """Exact display for an endpoint on the specified decimal grid."""
    n = q*GRID
    assert n.denominator == 1
    return f"{int(n)//GRID}.{int(n)%GRID:014d}"


def report_threshold(p, k, target):
    lo, hi = threshold(p, k, target)
    if lo == hi:
        print("Odd-column threshold:", hi)
    else:
        print("Odd-column threshold strictly between", decimal(lo), "and", decimal(hi))
    if hi <= LIMIT:
        print("The strict finite-word inequality holds exactly up to and including the threshold.")
    else:
        print("All weights through 9/2 satisfy the strict inequality.")
        print("Above 9/2 this root is only a necessary upper bound for finite words.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("P", type=int, help="minimum extra length minus two")
    parser.add_argument("K", type=int, help="first retained score")
    parser.add_argument("z", type=_rational, nargs="?", help="multiplier for each extra hit")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--columns", action="store_true", help="only optimize fixed-score limits")
    group.add_argument("--target", type=_rational, help="test whether every finite gap is strictly larger")
    group.add_argument("--threshold", type=_rational, help="find the critical weight for a target in [0,1/8]")
    args = parser.parse_args()
    p, k, z = args.P, args.K, args.z
    if (z is None) != (args.threshold is not None):
        parser.error("Supply z unless using --threshold, in which case omit z.")
    try:
        if args.threshold is not None:
            return report_threshold(p, k, args.threshold)
        a, b = column_candidates(p, k, z)
        if args.columns:
            print("Infimum of fixed-column limits:", min(a, b))
            if z > 1:
                print("A finite word length may give a smaller gap.")
            return
        if args.target is not None:
            holds = strict(p, k, z, args.target)
            print(f"All supported finite gaps > {args.target}?", "Yes" if holds else "No")
            return
        if 1 < z <= LIMIT and min(a, b) > LOW:
            print(f"Proved bounds: 1/8 < infimum <= {min(a, b)}.")
            print("An exact global value is not implemented for these parameters.")
            return
        answer, spans = sharp(p, k, z)
    except ValueError as exc:
        parser.error(str(exc))
    print("Infimum over all allowed patterns, word lengths and retained scores:", answer)
    if spans:
        print("Base 10, extra 100 or 110, score 3.")
        for lo, hi in spans:
            print("Minimizing word length:", lo if lo == hi else f"{lo} through {hi}")
    else:
        print("Strict at every finite word length.")
        if answer == b:
            print("Limit with base 10, descending extra of length", p+2,
                  "and score", k+1-k % 2)
        if answer == a and k % 2 == 0:
            print("Limit with base 10 and score", k,
                  "as word length, then descending extra length, tend to infinity.")


if __name__ == "__main__":
    main()
