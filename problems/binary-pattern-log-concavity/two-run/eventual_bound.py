"""Strict log-concavity of every sufficiently long row, all two-run pairs.

P is the minimum extra length minus two and K is the minimum retained score.
The upper endpoint is included only before the first open odd column.

    python3 eventual_bound.py 1 17
    python3 eventual_bound.py 1 19 --weight 20.41
    python3 eventual_bound.py 2 --first-open
    python3 eventual_bound.py 1 19 --row 10000
    python3 eventual_bound.py 2 --first-odd-tie

Only integer arithmetic is used. The limiting test needs no expansion up
to the size of the score. The optional --row checks one finite polynomial.
See envelope-eventual.md and eventual-minimum.md for the proofs.
"""

from argparse import ArgumentParser, ArgumentTypeError
from fractions import Fraction
from functools import lru_cache
from math import comb


def _positive(*values):
    if any(not isinstance(v, int) or v <= 0 for v in values):
        raise ValueError("Require positive integers")


def _power(lo, hi, m, scale):
    """Outward-rounded m-th power of a nonnegative interval, scale fixed."""
    left = right = scale
    while m:
        if m % 2:
            left, right = left*lo//scale, (right*hi+scale-1)//scale
        m //= 2
        if m:
            lo, hi = lo*lo//scale, (hi*hi+scale-1)//scale
    return left, right


def _critical_sign(m, a, b, exponent):
    """Sign of (1-theta^2)(1-r)^2 - 4*m^exponent*r at theta=a/b in (0,1).

    r=((1-theta)/(1+theta))^m. For even m, the critical theta
    is irrational, so repeated precision doubling terminates.
    """
    scale_factor = 4*m**exponent
    bits = max(64, scale_factor.bit_length()+m.bit_length()+b.bit_length()+12)
    while True:
        scale = 1 << bits
        d, rem = divmod((b-a)*scale, b+a)
        lo, hi = _power(d, d+bool(rem), m, scale)
        if (b*b-a*a)*(scale-hi)**2 > scale_factor*hi*scale*b*b:
            return 1
        if (b*b-a*a)*(scale-lo)**2 < scale_factor*lo*scale*b*b:
            return -1
        bits *= 2


@lru_cache(maxsize=2048)
def _root(m, bits, exponent=1):
    """Bracket theta_m by consecutive multiples of 2^(-bits)."""
    if m < 2 or m % 2:
        raise ValueError("Require even m >= 2")
    if exponent not in (1, 3) or (exponent == 3 and m < 4):
        raise ValueError("Invalid root family")
    # e^(m*s) <= 3*m^(exponent/2)*e^s at the root, theta=tanh(s)<s.
    # This keeps the search short even at huge scores.
    unit = 1 << bits
    hi = min(unit, ((2+exponent*m.bit_length())*unit+m-2)//(m-1))
    lo = 0
    while lo+1 < hi:
        mid = (lo+hi)//2
        if _critical_sign(m, mid, 1 << bits, exponent) > 0:
            hi = mid
        else:
            lo = mid
    return lo, hi, 1 << bits


def closed(p, k):
    """Whether the eventual log-concavity endpoint is included."""
    _positive(p, k)
    m = k+2-k % 2
    if m == 2:
        return True
    bits = max(24, m.bit_length()+12)
    while True:
        a, b, d = _root(m, bits)

        # Compare the positive squares in the contact test. Use both
        # endpoints independently, without assuming a difference is monotone.
        def left(x):
            return m*(m-1)**2*x*x*((m+1)*d*d-x*x)

        def right(x):
            return ((p+1)*(m+1)*d*d+2*m*x*x)**2

        if left(b) < right(a):
            return True
        if left(a) > right(b):
            return False
        bits *= 2


def first_open(p):
    """First odd score at which the strict endpoint becomes open."""
    _positive(p)
    a, b = 1, 2
    while closed(p, 2*b-1):
        a, b = b, b*2
    while a+1 < b:
        c = (a+b)//2
        if closed(p, 2*c-1):
            a = c
        else:
            b = c
    return 2*b-1


def odd_at_tie(p, k):
    """Odd beats even at the tied column limits, lower weight zero.

    This compares the two type IV columns only. See eventual-minimum.md
    for the separate density test.
    """
    _positive(p, k)
    if k % 2:
        raise ValueError("Tied column limits require an even cutoff")
    m = k+2
    bits = max(24, m.bit_length()+12)
    while True:
        a, b, d = _root(m, bits, 3)

        def odd_wins(x):
            left = (m+1)*(m*(m-3-p)+1)*d*d-2*m*x*x
            right = m*(m-1)**2*x*x*((m**3+1)*d*d-x*x)
            return left > 0 and left*left > right

        if odd_wins(b):
            return True
        if not odd_wins(a):
            return False
        bits *= 2


def first_odd_tie(p):
    """Least even cutoff where the odd type IV column wins a tied limit."""
    _positive(p)
    # Psi_(k+2) < k, so all k <= p still select the even column.
    a, step = p//2, 1
    while not odd_at_tie(p, 2*(a+step)):
        a, step = a+step, 2*step
    b = a+step
    while a+1 < b:
        c = (a+b)//2
        if odd_at_tie(p, 2*c):
            b = c
        else:
            a = c
    return 2*b


def interval(p, k, digits=14):
    """Rational endpoint or adjacent decimal bounds of width 10^(-digits)."""
    _positive(p, k)
    if not isinstance(digits, int) or digits < 0:
        raise ValueError("Require a nonnegative number of digits")
    m = k+2-k % 2
    if m == 2:
        return (Fraction(p*p, 2),)*2
    unit = 10**digits
    bits = 3*m.bit_length()+2*p.bit_length()+unit.bit_length()+8
    while True:
        a, b, d = _root(m, bits)
        if a:
            lo = p*p*(d*d-b*b)*unit//(4*b*b)
            hi = p*p*(d*d-a*a)*unit//(4*a*a)
            if lo == hi:
                return Fraction(lo, unit), Fraction(lo+1, unit)
        bits *= 2


def eventual(p, k, weight):
    """True iff every sufficiently long row is strict at the given weight."""
    _positive(p, k)
    z = Fraction(weight)
    if z < 0:
        raise ValueError("Require nonnegative weight")
    if k == 1:
        return 2*z <= p*p
    # For m >= 4 the critical weight is irrational.
    bits = max(32, k.bit_length()*2)
    m = k+2-k % 2
    while True:
        a, b, d = _root(m, bits)
        if 4*z*b*b <= p*p*(d*d-b*b):
            return True
        if 4*z*a*a >= p*p*(d*d-a*a):
            return False
        bits *= 2


def _iv_counts(p, n, k):
    """Coefficients in z of score k for one shortest descending split."""
    result = []
    for i in range(k//2+1):
        q = k-2*i
        if p == 1:
            total = comb(n-i-q, k+1) if n >= i+q else 0
        else:
            total = sum((-1)**v*comb(q, v)*comb(n-p*(i+v), k+1+q)
                        for v in range(q+1) if n >= p*(i+v)+k+1+q)
        result.append(comb(k-i, i)*total)
    return result


def determinant(p, k, n):
    """Coefficients of b_j^2 - b_(j-1) b_(j+1) in the type IV test."""
    _positive(p, k, n)
    j = k+1-k % 2
    left, center, right = (_iv_counts(p, n, h) for h in (j-1, j, j+1))
    result = [0]*(j+1)
    for sign, a, b in ((1, center, center), (-1, left, right)):
        for i, x in enumerate(a):
            for h, y in enumerate(b):
                result[i+h] += sign*x*y
    return result


def row_interval(p, k, n, digits=14):
    """Exact test-column root or strict bracketing at a given word length.

    This checks the polynomial signs of the test column. At an individual
    small n, another column might still fail earlier.
    """
    if not isinstance(digits, int) or digits < 0:
        raise ValueError("Require a nonnegative number of digits")
    coeff = determinant(p, k, n)
    if min(coeff[:-1]) <= 0 or coeff[-1] >= 0:
        raise ValueError("The test column lacks the required coefficient signs at this n")
    unit = 10**digits
    c = [x*unit**i for i, x in enumerate(reversed(coeff))]

    def value(a):
        total = c[0]
        for x in c[1:]:
            total = a*total+x
        return total

    lo, hi = 0, unit
    while value(hi) > 0:
        lo, hi = hi, 2*hi
    while lo+1 < hi:
        mid = (lo+hi)//2
        if value(mid) > 0:
            lo = mid
        else:
            hi = mid
    if value(hi) == 0:
        lo = hi
    return Fraction(lo, unit), Fraction(hi, unit)


def _weight(text):
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise ArgumentTypeError("Use an integer, decimal or fraction") from exc


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("P", type=int, help="minimum extra length minus two")
    parser.add_argument("K", type=int, nargs="?", help="first retained score")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--first-open", action="store_true", help="first excluded endpoint")
    group.add_argument("--weight", type=_weight, help="test a nonnegative rational weight")
    group.add_argument("--row", type=int, help="check the type IV polynomial at this word length")
    group.add_argument("--first-odd-tie", action="store_true", help="column tie switch")
    args = parser.parse_args()
    p, k = args.P, args.K
    if (args.first_open or args.first_odd_tie) != (k is None):
        parser.error("Supply K except when using --first-open or --first-odd-tie.")
    try:
        if args.first_odd_tie:
            print("First even cutoff where the odd column wins a tie:", first_odd_tie(p))
            print("Lower weight zero, tied type IV limits. Compare density separately.")
            return
        if args.first_open:
            j = first_open(p)
            print("First odd score with excluded endpoint:", j)
            print("First cutoff with excluded endpoint:", j-1)
            return
        if args.weight is not None:
            holds = eventual(p, k, args.weight)
            print("Strict log-concavity for all sufficiently long rows?", "Yes" if holds else "No")
            return
        if args.row is None:
            lo, hi = interval(p, k)
        else:
            lo, hi = row_interval(p, k, args.row)
            print("Test column only, type IV at n =", args.row)
        print("First retained odd score:", k+1-k % 2)
        if lo == hi:
            print("Critical weight:", lo)
        else:
            def decimal(v):
                whole, digits = divmod(int(v*10**14), 10**14)
                return f"{whole}.{digits:014d}"

            print("Critical weight strictly between", decimal(lo), "and", decimal(hi))
        if args.row is not None:
            print("The test column is strict below this root and equal at the root.")
            print("Other columns are excluded by the theorem only for sufficiently large n.")
            return
        print("Included at equality?", "Yes" if closed(p, k) else "No")
        print("This tests all sufficiently long words. A shorter word can fail.")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
