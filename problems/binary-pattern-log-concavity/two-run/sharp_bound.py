"""Exact global values in the two explicit regimes of envelope.md.

Examples:
    python3 sharp_bound.py 2 2 1
    python3 sharp_bound.py 1 3 4.41343602383812
    python3 sharp_bound.py 1 3 6 --columns

The arguments are the minimum extra length minus two, the positive cutoff
and the hit weight as a rational number. No upper word length is required.
"""

from argparse import ArgumentParser, ArgumentTypeError
from fractions import Fraction

from verify_envelope_minimum import extrema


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
    if min(p, k) < 1 or z < 0:
        raise ValueError("Require P,K >= 1 and z >= 0")
    if z <= 1:
        return min(column_candidates(p, k, z)), []
    if p == 1 and k in (2, 3) and Fraction(22, 5) <= z <= Fraction(9, 2):
        # The separation theorem leaves just this single column.
        return extrema("IV", 1, 3, z)
    raise ValueError("This calculator covers 0 <= z <= 1, plus 4.4 <= z <= 4.5 "
                     "at P=1 with K=2 or 3. See envelope-effective.md for the general proof.")


def _weight(text):
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise ArgumentTypeError("Use an integer, decimal or fraction such as 3/5") from exc


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("P", type=int, help="minimum extra length minus two")
    parser.add_argument("K", type=int, help="first retained score")
    parser.add_argument("z", type=_weight, help="multiplier for each extra hit")
    parser.add_argument("--columns", action="store_true",
                        help="only optimize fixed-score limits, for any nonnegative z")
    args = parser.parse_args()
    try:
        if args.columns:
            answer = min(column_candidates(args.P, args.K, args.z))
            print("Infimum of fixed-column limits:", answer)
            if args.z > 1:
                print("A finite word length may give a smaller gap.")
            return
        answer, spans = sharp(args.P, args.K, args.z)
    except ValueError as exc:
        parser.error(str(exc))
    print("Infimum over all patterns, word lengths and retained scores:", answer)
    if spans:
        print("Base 10, extra 100 or 110, score 3.")
        for lo, hi in spans:
            print("Minimizing word length:", lo if lo == hi else f"{lo} through {hi}")
    else:
        print("Strict at every finite word length.")
        a, b = column_candidates(args.P, args.K, args.z)
        if answer == b:
            print("Limit with base 10, descending extra of length", args.P+2,
                  "and score", args.K+1-args.K % 2)
        if answer == a and args.K % 2 == 0:
            print("Limit with base 10 and score", args.K,
                  "as word length, then descending extra length, tend to infinity.")


if __name__ == "__main__":
    main()
