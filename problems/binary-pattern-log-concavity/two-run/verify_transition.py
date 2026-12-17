"""Exact finite certificates for the odd-column transition theorem.

See sign-transition.md for the infinite-domain argument. The convention
in this file is N = n - 1. The first nonpositive value is sought in N.
Only the Python standard library and the companion counting functions
are used. No assumption about monotonicity of G is made.
"""

from math import comb

from row_recurrence import mixed_rows
from verify_columns import count, differences, parameters


def mass(p, k):
    previous, current = 1, p + 1
    for _ in range(k):
        previous, current = current, p * current + previous
    return current


def determinant(p, k, N):
    """b(n,k)^2 times (G(n,k)-1) with n=N+1."""
    center = count(N+1, k, p)
    adjacent = count(N+1, k-1, p) * count(N+1, k+1, p)
    return k * center**2 - (k+1) * adjacent


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


def region(k, q, offset):
    """A single quadrant. The tail has one strictly negative top term."""
    degree = 4*k + 2
    grid = range(degree+1)
    tail = q == k+2
    rows = []
    for y in grid:
        values = []
        for x in grid:
            n, p = parameters(k, q, offset, x, y)
            value = determinant(p, k, n-1)
            if n >= 2*k+1 and (not tail or x < 2*k):
                require(value > 0, "supported grid value", p, k, n, value)
            values.append(value)
        rows.append(differences(values))
    checked = 0
    for i, column in enumerate(zip(*rows)):
        for j, c in enumerate(differences(column)):
            key = (k, q, offset, i, j)
            if i+j > degree or (tail and i > 2*k):
                require(c == 0, "degree", key, c)
            if tail and i == 2*k:
                # In this region p = y+2. Cassini gives the top coefficient.
                expected = -k * comb(2*k, k) * (2 if j == 0 else int(j == 1))
                require(c == expected, "leading term", key, c, expected)
            else:
                require(c >= 0, "negative coefficient", key, c)
            checked += 1
    return checked


def brackets(k):
    """For p>=1 evaluate the two sides at N=C^2 and N=3C^2."""
    degree = (4*k+2)*(2*k+2)
    for factor, sign in ((1, 1), (3, -1)):
        values = []
        for p in range(1, degree+2):
            N = factor * mass(p, k)**2
            require(N >= (k+2)*p, "outside tail", p, k, N)
            values.append(sign * determinant(p, k, N))
        coeffs = differences(values)
        require(coeffs[0] > 0 and min(coeffs) >= 0, "bracket", k, factor)
    return 2*(degree+1)


def fibonacci_case(k):
    """p=1, where the words have positive column k iff 2N>=3k."""
    N0 = k+2
    for N in range((3*k+1)//2, N0):
        require(determinant(1, k, N) > 0, "before tail", k, N)
    values = [determinant(1, k, N0+x) for x in range(2*k+1)]
    coeffs = differences(values)
    require(coeffs[-1] == -k * comb(2*k, k), "leading coefficient", k)
    require(min(coeffs[:-1]) >= 0 and max(coeffs[:-1]) > 0, "tail", k)
    for x in range(2*k):
        if 2*(N0+x) >= 3*k:
            require(values[x] > 0, "supported value", k, x)
    square = mass(1, k)**2
    require(determinant(1, k, square) > 0 > determinant(1, k, 3*square),
            "bracket", k)
    return len(coeffs)


def first_nonpositive(p, k):
    """Exact binary search in the proved bracket for p>=1 and odd k>=1."""
    if p < 1 or k < 1 or k % 2 != 1:
        raise ValueError("Use p >= 1 and a positive odd k.")
    lo = mass(p, k)**2
    hi = 3*lo
    while lo+1 < hi:
        mid = (lo+hi)//2
        if determinant(p, k, mid) > 0:
            lo = mid
        else:
            hi = mid
    return hi


def cross_check():
    """Independent finite checks against row recurrence, on both parities."""
    cases = 0
    for p in range(1, 16):
        state = {}
        for n, row in enumerate(mixed_rows(p+2, 200), 1):
            for k in range(1, len(row)):
                right = row[k+1] if k+1 < len(row) else 0
                d = k*row[k]**2 - (k+1)*row[k-1]*right
                # 0 = positive, 1 = equality, 2 = negative
                level = int(d <= 0) + int(d < 0)
                require(level >= state.get(k, 0), "multiple switches", p, k, n)
                require(level != 1 or state.get(k, 0) == 0, "repeated tie", p, k, n)
                if level:
                    require(k % 2 and n-1 > mass(p, k)**2, "premature", p, k, n)
                if k % 2 and n-1 >= 3*mass(p, k)**2:
                    require(d < 0, "late", p, k, n)
                state[k] = level
                cases += 1
    return cases


def main():
    tables = entries = bounds = 0
    for k in range(1, 11, 2):
        for q in range(1, k+3):
            for offset in range(1 if q == k+2 else 2):
                entries += region(k, q, offset)
                tables += 1
        bounds += brackets(k)
    fib = sum(fibonacci_case(k) for k in range(1, 21, 2))
    print(f"p>=2: {tables} regions, {entries:,} Newton coefficients")
    print(f"Bracket certificates: {bounds:,} coefficients")
    print(f"p=1: {fib} Newton coefficients")
    print(f"Row recurrence cross-check: {cross_check():,} supported positions")
    for p in range(1, 5):
        ns = []
        for k in (1, 3, 5, 7, 9):
            T = first_nonpositive(p, k)
            require(determinant(p, k, T-1) > 0 >= determinant(p, k, T),
                    "threshold", p, k, T)
            require(determinant(p, k, T+1) < 0, "after threshold", p, k, T)
            ns.append(T+1)
        print(f"p={p}, first word lengths with G<=1 for k=1,3,5,7,9: {ns}")
    require(determinant(1, 1, 24) == 0, "equality at n=25")


if __name__ == "__main__":
    main()
