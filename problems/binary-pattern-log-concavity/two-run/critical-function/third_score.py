"""Exact calculation for the band K <= score <= 3.

python3 -B -E -S third_score.py P K z [--length n] [--places 18]
python3 -B -E -S third_score.py P K --pair n m

Give z as an integer, fraction or decimal, in the original units.
A failure also excludes z for the full problem. A pass concerns this
band only. See Lean/Third.md for first failures and Lean/ThirdOptimal.md
for the minimum, adjacent ties and the inverse problem.
"""

import argparse
from fractions import Fraction
from math import comb
from typing import NamedTuple


FIRST = {1: 8, 2: 18}


def in_band(P, K, z):
    if P < 1 or K not in (1, 2, 3) or z < 0:
        raise ValueError("require P >= 1, 1 <= K <= 3, z >= 0")
    if not isinstance(z, (int, Fraction)):
        raise TypeError("use an integer or Fraction for an exact weight")


def on_cap(P, K, z):
    """All supported centers in the band pass, including at equality."""
    in_band(P, K, z)
    if K == 1 or P >= 3:
        return True
    if P == 1:
        return 3 + z*(16 + z*(30 + z*(10 - 4*z))) >= 0
    return 512 + z*(704 + z*(336 + z*(38 - z))) >= 0


def counts(P, n, z):
    """Three consecutive word counts in direction IV, p=P, k=3.

    The binomial differences are untruncated at every eligible length.
    The per-call number of arithmetic operations is independent of n.
    """
    if P not in FIRST or n < FIRST[P]:
        raise ValueError("require P=1 and n>=8, or P=2 and n>=18")
    x, y, v, w = (n - i*P for i in range(1, 5))
    a = comb(n, 5) - 2*comb(x, 5) + comb(y, 5) + z*comb(x, 3)
    b = (comb(n, 7) - 3*comb(x, 7) + 3*comb(y, 7) - comb(v, 7)
         + 2*z*(comb(x, 5) - comb(y, 5)))
    c = (comb(n, 9) - 4*comb(x, 9) + 6*comb(y, 9) - 4*comb(v, 9) + comb(w, 9)
         + 3*z*(comb(x, 7) - 2*comb(y, 7) + comb(v, 7)) + z*z*comb(y, 5))
    return a, b, c


def comparison(P, n, z):
    """The sign is that of the gap minus the reference for K=2 or 3."""
    a, b, c = counts(P, n, z)
    return (4*b*b - 5*a*c)*(P**3 + 2*P*z)**2 + 4*z**3*b*b


def first_true(start, test):
    """Least integer >= start passing a monotone, eventually true test."""
    lo, hi = start - 1, start
    while not test(hi):
        lo, hi = hi, 2*hi
    while hi - lo > 1:
        m = (lo + hi) // 2
        if test(m):
            hi = m
        else:
            lo = m
    return hi


def first_failure(P, K, z):
    """Least failing length, or None if every length passes."""
    if on_cap(P, K, z):
        return None
    return first_true(FIRST[P], lambda n: comparison(P, n, z) < 0)


def bracket(test, places):
    """Two neighboring multiples of 10^-places or an exact grid root.

    The input is positive before its unique positive root and negative
    afterwards. All sign decisions use exact fractions.
    """
    if places < 0:
        raise ValueError("places must be nonnegative")
    q = 10**places
    b = first_true(1, lambda m: test(Fraction(m, q)) <= 0)
    hi = Fraction(b, q)
    return (hi if test(hi) == 0 else Fraction(b - 1, q)), hi


def length_cut(P, n, places=18):
    """Bracket the first contact at exactly this length for K=2 or 3."""
    return bracket(lambda z: comparison(P, n, z), places)


# The first pair that can tie consists of lengths m and m+1.
PIVOT = {1: 10, 2: 30}


def step(P, n, z):
    """Positive when n+1 has a smaller gap, zero at an adjacent tie."""
    a, b, c = counts(P, n, z)
    u, v, w = counts(P, n+1, z)
    return u*w*b*b - a*c*v*v


def candidates(P, n):
    """All possible optimum lengths when the first failure is at n."""
    if P not in FIRST or n < FIRST[P]:
        raise ValueError("require P=1 and n>=8, or P=2 and n>=18")
    return range(max(PIVOT[P], 2*n-P-5), 2*n-P-2)


def gap(P, m, z):
    a, b, c = counts(P, m, z)
    return 4*(1-Fraction(a*c, b*b))


def reference(P, K, z):
    """The two branches retain the original cutoff."""
    if K == 1:
        return Fraction(2, 3)*(1-Fraction(2*z, P**2))
    odd = Fraction(4, 5)*(1-Fraction(4*z**3, (P**3 + 2*P*z)**2))
    return min(Fraction(K+1, K+2), odd)


class Result(NamedTuple):
    first_failure: int | None
    minimizing_lengths: tuple[int, ...]
    infimum: Fraction


def solve(P, K, z):
    """The infimum, every optimal length and the first failure in this band."""
    n = first_failure(P, K, z)
    if n is None:
        return Result(None, (), reference(P, K, z))
    gaps = [(m, gap(P, m, z)) for m in candidates(P, n)]
    low = min(g for m, g in gaps)
    return Result(n, tuple(m for m, g in gaps if g == low), low)


def realize(P, K, n, m):
    """A rational weight with first failure n and unique optimal length m.

    Meet both strict lower tests by doubling. If either predecessor
    already loses its strict inequality, bisect the lower tests' bracket.
    The interlacing theorem gives a nonempty open interval, so the
    simultaneous test terminates, even when its width is unknown.
    """
    if K not in (2, 3):
        raise ValueError("a first failure requires K=2 or K=3 in this band")
    if m not in candidates(P, n):
        raise ValueError(f"possible optimum lengths at n={n} are {tuple(candidates(P, n))}")

    def above(z):
        return comparison(P, n, z) < 0 and step(P, m, z) < 0

    def below(z):
        return ((n == FIRST[P] or comparison(P, n-1, z) > 0) and
                (m == PIVOT[P] or step(P, m-1, z) > 0))

    a, b = Fraction(0), Fraction(1)
    while not above(b):
        a, b = b, 2*b
    while not below(b):
        z = (a+b)/2
        if above(z):
            b = z
        else:
            a = z
    return b


def switch(P, n, places=18):
    """Bracket the unique switch at lengths n and n+1 in direction IV."""
    if P not in PIVOT or n < PIVOT[P]:
        raise ValueError("require P=1 and n>=10, or P=2 and n>=30")
    return bracket(lambda z: step(P, n, z), places)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("P", type=int)
    parser.add_argument("K", type=int)
    parser.add_argument("z", type=Fraction, nargs="?")
    parser.add_argument("--pair", nargs=2, type=int, metavar=("N", "M"),
                        help="find a weight with first failure N and unique optimum length M")
    parser.add_argument("--length", type=int, help="also isolate the threshold for this length")
    parser.add_argument("--places", type=int, default=18)
    args = parser.parse_args()
    P, K, z = args.P, args.K, args.z
    try:
        if (z is None) == (args.pair is None):
            raise ValueError("give either a weight or --pair N M")
        if args.pair is not None:
            z = realize(P, K, *args.pair)
        n, lengths, low = solve(P, K, z)
        if args.places < 0 or (args.length is not None and args.length < 1):
            raise ValueError("require places >= 0 and length >= 1")
        print(f"P={P}, K={K}, z={z}, center scores {K} through 3")
        if n is None:
            print("Every supported finite center in this band is strictly above the reference.")
        else:
            print(f"First failing length {n}. Every length >= {n} fails in IV at p={P}, k=3.")
            print("All minimizing lengths in this band:", *lengths)
        print("Infimum in this band:", low)
        if args.length is not None:
            if K == 1 or P not in FIRST or args.length < FIRST[P]:
                print(f"Length {args.length} passes strictly at every nonnegative weight.")
            else:
                a, b = length_cut(P, args.length, args.places)
                print(f"Length {args.length} threshold in [{a}, {b}]. Failure is strictly above it.")
                if args.length >= PIVOT[P]:
                    a, b = switch(P, args.length, args.places)
                    print(f"Switch at lengths {args.length} and {args.length+1} in [{a}, {b}].")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
