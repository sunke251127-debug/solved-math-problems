"""Exact Newton-basis certificates for {10, 0^a 1^b}, a+b=p+2 >= 4.

For fixed k, this verifies the strict column inequality for every p >= 2
and n >= 2*k+1.  It uses integer arithmetic and no external packages.
The interpolation degree and domain partition are justified below.
"""

from argparse import ArgumentParser
from math import comb


def count(n, k, p):
    """Extract [z^n t^k] of the mixed-pattern generating function.

    With A = (1-z)^2 - t*z^2 its expansion is
      z/A + sum_{l>=1} (t-1)^l z^((p+2)l) t^(l-1) (A+t*z)/A^(l+1).
    Use A+t*z = (1-z)*(1-z+t*z) and expand (t-1)^l. The two
    binomials in n have the same upper argument n-l*p-1.
    """
    total = comb(n, 2*k+1)
    for ell in range(1, min(k+1, (n-1)//p) + 1):
        top = n - ell*p - 1
        for j in range(min(ell, k+1-ell) + 1):
            first = comb(k+1-j, ell) * comb(top, 2*k+1-2*j)
            second = comb(k-j, ell) * comb(top, 2*k-2*j)
            total += (-1)**(ell-j) * comb(ell, j) * (first + second)
    return total


def residual(n, k, p):
    """Positive exactly when G > 1 + (-1)^k p*k/C_k^2 on positive support."""
    previous, current = 1, p+1
    for _ in range(k):
        previous, current = current, p*current + previous
    square = current**2
    center = count(n, k, p)
    adjacent = count(n, k-1, p) * count(n, k+1, p)
    return k * (square - (-1)**k * p) * center**2 - (k+1) * square * adjacent


def differences(values):
    """Return the coefficients of binom(x,i) in Newton interpolation at zero."""
    result = []
    while values:
        result.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return result


def parameters(k, q, offset, x, y):
    """Map the nonnegative quadrant to one polynomial region.

    For q=floor((n-1)/p) in 1..k+1 the remainder x+offset runs over
    0..p-1 as x runs over 0..p-2 and offset over 0,1. The final
    region covers all q >= k+2, where every binomial term is active.
    """
    if q == k+2:
        p = y + 2
        return q*p + 1 + x, p
    p = x + y + 2
    return q*p + 1 + x + offset, p


def certify_region(k, q, offset):
    # On this entire quadrant, the ell summation limits for k-1,k,k+1
    # are constant. For each j, count(n,j,p) has degree <= 2*j+1.
    # Since C_k has degree k+1 in p, the residual has degree <= 6*k+4.
    degree = 6*k + 4
    grid = range(degree + 1)
    row_coefficients = []
    for y in grid:
        values = []
        for x in grid:
            n, p = parameters(k, q, offset, x, y)
            value = residual(n, k, p)
            if n >= 2*k+1 and value <= 0:
                raise AssertionError(("supported grid point", k, n, p, value))
            values.append(value)
        row_coefficients.append(differences(values))

    positive = 0
    for i, column in enumerate(zip(*row_coefficients)):
        for j, coefficient in enumerate(differences(column)):
            if coefficient < 0 or (i+j > degree and coefficient != 0):
                raise AssertionError(("Newton coefficient", k, q, offset, i, j, coefficient))
            positive += coefficient > 0
    # Every binom(x,i)*binom(y,j) is nondecreasing on the nonnegative
    # integer quadrant. Truncating each coordinate at 'degree' preserves
    # n >= 2*k+1 whenever it held before: here q >= 1 and degree >= 2*k.
    # Thus strict positivity on the supported grid proves it everywhere.
    return len(grid)**2, positive


def certify_column(k):
    # If q=0, n<=p and count(n,j,p)=binom(n,2*j+1). The adjacent
    # product ratio is < k/(k+1)*(2*k+1)/(2*k+3). Since C_k >= (k+1)*p
    # by induction, p/C_k^2 <= 1/(2*(k+1)^2) < 2/(2*k+3).
    regions = [(q, offset) for q in range(1, k+2) for offset in (0, 1)]
    regions.append((k+2, 0))
    checked = positive = 0
    for q, offset in regions:
        size, nonzero = certify_region(k, q, offset)
        checked += size
        positive += nonzero
    print(f"k={k:2d}  regions={len(regions):2d}  coefficients={checked:6d}  positive={positive:5d}")
    return len(regions), checked, positive


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=10, help="last column to certify (default: 10)")
    args = parser.parse_args()
    if args.max_k < 1:
        parser.error("--max-k must be positive")
    totals = [certify_column(k) for k in range(1, args.max_k + 1)]
    regions, checked, positive = map(sum, zip(*totals))
    print(f"All {regions} regions certified: {positive} positive, {checked-positive} zero, 0 negative.")
