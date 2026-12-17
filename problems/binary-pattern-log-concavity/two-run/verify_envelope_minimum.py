"""Exact infimum in ONE column over every integer word length, z > 0 rational.

Run without arguments for the checks. Example: python3 verify_envelope_minimum.py IV 1 3 6
Arguments are orientation, extra length minus two, score and activity. This is
the last integer step of envelope-effective.md, not the global quantifier
elimination or the large-score cutoff. Uses only the Python standard library.
"""

from fractions import Fraction
from math import comb
from sys import argv

TAGS = {"I": (1, 1, 0), "II": (1, 0, 0), "III": (0, 0, 0), "IV": (0, 0, 1)}


def atoms(tag, p, j, z):
    """Terms of (3), scaled by denominator(z) ** (j+rho)."""
    edge, shift, extra = TAGS[tag]
    r, s = j+shift, j+extra
    a, b = z.numerator, z.denominator
    terms = []
    for h in range(edge+1):
        for i in range((r-h)//2+1):
            q = r-h-2*i
            c = comb(r-h-i, i)*a**i*b**(r-i)
            for v in range(q+1):
                terms.append((c*(-1)**v*comb(q, v), edge+p*(i+v), s+q))
    return terms


def count(terms, n):
    return sum(c*comb(n-t, r) for c, t, r in terms if n >= t+r)


def limit(tag, p, k, z):
    edge, shift, extra = TAGS[tag]
    r, s = k+shift, k+extra
    mass = [Fraction(1), Fraction(p+edge)]
    for _ in range(r):
        mass.append(p*mass[-1]+z*mass[-2])
    return (k+1)*(1-Fraction(s, s+1)*mass[r-1]*mass[r+1]/mass[r]**2)


def sign(x):
    return int(x > 0)-int(x < 0)


def differences(values):
    """Newton coefficients of the polynomial interpolating 0,1,..."""
    a = []
    while any(values):
        a.append(values[0])
        values = [b-c for c, b in zip(values, values[1:])]
    return a or [0]


def blocks(coeff, last):
    """Maximal integer intervals of constant sign in [0,last], None = infinity.

    If f(n) = sum a_j binom(n,j), its forward difference drops a_0.
    Work back from the highest difference. On each interval of nonzero
    sign of the difference the next polynomial is strictly monotone.
    """
    runs = [(0, last, sign(coeff[-1]))]
    for degree in range(len(coeff)-2, -1, -1):
        a = coeff[degree:]
        new = []

        def value(t):
            # Update the binomial coefficients without recomputing factorials.
            v, choose = a[0], 1
            for j, c in enumerate(a[1:], 1):
                if j > t:
                    break
                choose = choose*(t-j+1)//j
                v += c*choose
            return v

        def append(lo, hi, direction):
            if hi is not None and lo > hi:
                return
            if new and new[-1][2] == direction:
                assert new[-1][1]+1 == lo
                new[-1] = new[-1][0], hi, direction
            else:
                new.append((lo, hi, direction))

        for lo, hi, d in runs:
            if not d:
                append(lo, hi, sign(value(lo)))
                continue
            if d*value(lo) < 0:
                if hi is not None and d*value(hi) < 0:
                    append(lo, hi, -d)
                    continue
                # At infinity a strictly increasing integer polynomial
                # with positive forward differences must pass zero.
                l, r = lo, hi if hi is not None else lo+1
                while d*value(r) < 0:
                    r = 2*r-lo
                while r-l > 1:
                    mid = (l+r)//2
                    if d*value(mid) < 0:
                        l = mid
                    else:
                        r = mid
                append(lo, r-1, -d)
                lo = r
            if value(lo) == 0:
                append(lo, lo, 0)
                lo += 1
            append(lo, hi, d)
        runs = new
    return runs


def check_lengths(min_word, stride):
    if any(not isinstance(i, int) or i < 1 for i in (min_word, stride)):
        raise ValueError("require positive integers min_word and stride")


def extrema(tag, p, k, z, *, min_word=1, stride=1):
    """Infimum and attaining intervals on n = min_word + stride*i, i >= 0.

    Report word lengths, with both endpoints included. Between endpoints
    only members of this arithmetic progression are considered.
    """
    check_lengths(min_word, stride)
    if tag not in TAGS or min(p, k) < 1 or z <= 0:
        raise ValueError("require I/II/III/IV, p,k >= 1 and z > 0")
    z = Fraction(z)
    edge, shift, extra = TAGS[tag]
    start = ((3*k+edge+shift+2*extra+1)//2 if p == 1 else 2*k+shift+extra)

    def first(n):
        return max(0, (n-min_word+stride-1)//stride)

    def length(i):
        return min_word+stride*i

    # Cut in the index i, leaving all finite differences on a unit grid.
    start = first(start)
    kernels = [atoms(tag, p, j, z) for j in (k-1, k, k+1)]
    cuts = sorted({start} | {first(t+r) for row in kernels for _, t, r in row
                             if t+r > length(start)})
    # On each piece deg b_j <= 2j+shift+extra. The cleared difference
    # between adjacent G values has degree at most four times this at j=k.
    order = 4*(2*k+shift+extra)
    best = limit(tag, p, k, z)
    winners = []

    def ratio(i):
        left, mid, right = (count(row, length(i)) for row in kernels)
        assert mid > 0
        return left*right, mid*mid

    def include(i, end):
        nonlocal best
        top, bottom = ratio(i)
        gap = (k+1)*(1-Fraction(top, bottom))
        if gap < best:
            best = gap
            winners.clear()
        if gap == best:
            winners.append((i, end))

    for start, stop in zip(cuts, cuts[1:]+[None]):
        if stop is not None and stop-start <= order+1:
            for i in range(start, stop):
                include(i, i)
            continue
        data = [ratio(start+i) for i in range(order+2)]
        delta = [a*d-b*c for (a, b), (c, d) in zip(data, data[1:])]
        last = None if stop is None else stop-start-2
        for lo, hi, step in blocks(differences(delta), last):
            if step > 0:
                include(start+lo, start+lo)
            elif step < 0:
                if hi is not None:  # infinite decreasing tail already has its limit
                    include(start+hi+1, start+hi+1)
            else:
                include(start+lo, None if hi is None else start+hi+1)
    merged = []
    for lo, hi in winners:
        if merged and lo <= merged[-1][1]+1:
            merged[-1] = merged[-1][0], hi
        else:
            merged.append((lo, hi))
    return best, [(length(lo), None if hi is None else length(hi)) for lo, hi in merged]


def check_minima():
    """Compare to a suffix automaton and test the integer sign isolation."""
    from itertools import product
    from verify_dimer import evaluate, rows
    from verify_wide import TYPES

    # Includes zero polynomials, multiple roots and consecutive ties.
    for a in product(range(-2, 3), repeat=4):
        for end in (7, None):
            runs = blocks(list(a), end)
            assert runs[0][0] == 0 and runs[-1][1] == end
            for x, y in zip(runs, runs[1:]):
                assert x[1]+1 == y[0] and x[2] != y[2]
            for n in range(80 if end is None else end+1):
                value = sum(c*comb(n, i) for i, c in enumerate(a))
                assert next(s for l, h, s in runs if l <= n and (h is None or n <= h)) == sign(value)

    size, tested, columns = 36, 0, 0
    for tag, (base, bit, _, shift, _) in zip(TAGS, TYPES):
        for p in (1, 2, 3, 6, 35):
            extra = bit+str(1-int(bit))*(p+1)
            hist = list(rows(base, extra, size))
            for z in (Fraction(1, 3), Fraction(9, 2), Fraction(321)):
                a, b = z.numerator, z.denominator
                oracle = [evaluate(h, size, a, b) for h in hist]
                for k in range(8):
                    terms = atoms(tag, p, k, z)
                    for n, row in enumerate(oracle, 1):
                        assert count(terms, n) == row[k]*b**shift
                        tested += 1
                for k in range(1, 7):
                    best, intervals = extrema(tag, p, k, z)
                    assert best <= limit(tag, p, k, z)
                    for n, row in enumerate(oracle, 1):
                        if row[k] == 0:
                            continue
                        gap = (k+1)*(1-Fraction(row[k-1]*row[k+1], row[k]**2))
                        assert gap >= best
                        assert (gap == best) == any(l <= n and (h is None or n <= h)
                                                    for l, h in intervals)
                    for start, stride in ((1, 2), (8, 5)):
                        val, spans = extrema(tag, p, k, z, min_word=start, stride=stride)
                        assert best <= val <= limit(tag, p, k, z)
                        assert all(l >= start and (l-start) % stride == 0 and
                                   (h is None or (h-start) % stride == 0) for l, h in spans)
                        for n in range(start, size+1, stride):
                            row = oracle[n-1]
                            if row[k] > 0:
                                gap = (k+1)*(1-Fraction(row[k-1]*row[k+1], row[k]**2))
                                assert gap >= val
                                assert (gap == val) == any(l <= n and (h is None or n <= h)
                                                         for l, h in spans)
                    columns += 1
    print(f"{tested:,} coefficients, {columns:,} columns, {2*columns:,} progressions and 1,250 polynomial sign charts checked.")


if __name__ == "__main__":
    if len(argv) == 1:
        if not __debug__:
            raise SystemExit("Assertions must be enabled")
        check_minima()
    elif len(argv) == 5:
        key, length, score, weight = argv[1:]
        answer, places = extrema(key, int(length), int(score), Fraction(weight))
        print("Fixed-column infimum:", answer)
        print("Minimizing lengths (inclusive intervals):", places or "limit only")
    else:
        raise SystemExit("Usage: python3 verify_envelope_minimum.py [I|II|III|IV p k z]")
