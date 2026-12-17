"""Exact bounds for overlapping two-run patterns. See envelope-endpoint.md.

Examples:
    python3 sharp_bound.py 2 2 1
    python3 sharp_bound.py 2 2 4.5
    python3 sharp_bound.py 1 7 4.5 --target 1/8
    python3 sharp_bound.py 1 3 4.41343602383812
    python3 sharp_bound.py 1 3 9/2 --min-word 1000
    python3 sharp_bound.py 1 3 9/2 --min-word 2 --stride 2
    python3 sharp_bound.py 1 3 6 --columns
    python3 sharp_bound.py 1 2 1.5 --target 1/8
    python3 sharp_bound.py 1 2 --threshold 0

P is the minimum extra length minus two. K is the score cutoff.
For 0 <= z <= 9/2, the answer is also sharp over every interval [l,z],
0 <= l <= z, even on n = min_word + stride*i, i >= 0.
All arguments use exact integers, decimals or fractions. The threshold
command uses a rational enclosure if the root is not on the decimal grid.
"""

from argparse import ArgumentParser, ArgumentTypeError
from fractions import Fraction

from verify_envelope_minimum import check_lengths, extrema

LIMIT = Fraction(9, 2)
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


def past_endpoint(z):
    """Sign of the unique positive quartic crossing, without rounding."""
    z = Fraction(z)
    return (((4*z-10)*z-30)*z-16)*z-3 > 0


def sharp(p, k, z, *, min_word=1, stride=1):
    """Infimum and attaining intervals along n = min_word + stride*i, i >= 0."""
    check_lengths(min_word, stride)
    z = Fraction(z)
    bound = min(column_candidates(p, k, z))
    if z > LIMIT:
        raise ValueError("The global solver covers 0 <= z <= 9/2. Try --target or --columns.")
    if p == 1 and k in (2, 3) and past_endpoint(z):
        return extrema("IV", 1, 3, z, min_word=min_word, stride=stride)
    return bound, []


def strict(p, k, z, target, *, min_word=1, stride=1):
    """Test arbitrary rational targets, distinguishing attainment at equality."""
    check_lengths(min_word, stride)
    z, target = Fraction(z), Fraction(target)
    bound = min(column_candidates(p, k, z))
    if target > bound:
        return False
    if p == 1 and k in (2, 3) and past_endpoint(z) and target == bound:
        return False  # The third column eventually lies strictly below its limit.
    value, lengths = sharp(p, k, z, min_word=min_word, stride=stride)
    return target < value or (target == value and not lengths)


def threshold(p, k, target):
    """Enclose the odd-column root. It is sharp for finite words if <= 9/2."""
    target = Fraction(target)
    if min(p, k) < 1 or target < 0:
        raise ValueError("Require P,K >= 1 and a nonnegative threshold target")
    if target > Fraction(k+1, k+2):
        raise ValueError("No weight qualifies: the target exceeds (K+1)/(K+2)")
    if k == 1:
        root = p*p*(2-3*target)/4
        return root, root

    def difference(i):
        return column_candidates(p, k, Fraction(i, GRID))[1]-target

    if difference(0) == 0:
        return Fraction(0), Fraction(0)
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
    if min(p, k) >= 1 and target > Fraction(k+1, k+2):
        print("No nonnegative weight qualifies. The target exceeds (K+1)/(K+2).")
        return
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
    parser.add_argument("--min-word", type=int, default=1,
                        help="minimum retained word length (positive, default 1)")
    parser.add_argument("--stride", type=int, default=1,
                        help="spacing of retained lengths from --min-word (default 1)")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--columns", action="store_true", help="only optimize fixed-score limits")
    group.add_argument("--target", type=_rational, help="test whether every finite gap is strictly larger")
    group.add_argument("--threshold", type=_rational, help="find the critical weight for a nonnegative target")
    args = parser.parse_args()
    p, k, z = args.P, args.K, args.z
    if min(args.min_word, args.stride) < 1:
        parser.error("--min-word and --stride require positive integers.")
    if (z is None) != (args.threshold is not None):
        parser.error("Supply z unless using --threshold, in which case omit z.")
    try:
        if args.threshold is not None:
            return report_threshold(p, k, args.threshold)
        a, b = column_candidates(p, k, z)
        if args.columns:
            print("Infimum of fixed-column limits:", min(a, b))
            if p == 1 and k in (2, 3) and past_endpoint(z):
                print("For base 10 with 100 or 110, score 3 gives a smaller gap at all sufficiently large lengths.")
            elif z > LIMIT:
                print("A finite word length may give a smaller gap.")
            return
        if args.target is not None:
            holds = strict(p, k, z, args.target, min_word=args.min_word, stride=args.stride)
            print(f"All supported finite gaps > {args.target}?", "Yes" if holds else "No")
            return
        answer, spans = sharp(p, k, z, min_word=args.min_word, stride=args.stride)
    except ValueError as exc:
        parser.error(str(exc))
    domain = (f"n >= {args.min_word}" if args.stride == 1 else
              f"n = {args.min_word} + {args.stride}*i, i >= 0")
    print(f"Infimum over all allowed patterns, word lengths {domain} and retained scores:", answer)
    print("The same value holds on any closed activity interval ending at", str(z)+".")
    if spans:
        print("Base 10, extra 100 or 110, score 3.")
        for lo, hi in spans:
            print("Minimizing word length:", lo if lo == hi else f"{lo} and {hi}")
    else:
        print("Strict at every retained finite word length.")
        if answer == b:
            print("Limit with base 10, descending extra of length", p+2,
                  "and score", k+1-k % 2)
        if answer == a and k % 2 == 0:
            print("Limit with base 10 and score", k,
                  "as word length, then descending extra length, tend to infinity.")


if __name__ == "__main__":
    main()
