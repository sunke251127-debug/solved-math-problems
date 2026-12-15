"""Finite proof for the first ten rows of the weighted tiling kernel.

See weighted-kernel.md for degree bounds, chart coverage and the argument
from these coefficients to the full parameter domain. Standard library only.
"""

from functools import lru_cache
from itertools import product
from math import comb


def row_z(r, s, N, p, boundary):
    """Coefficients of z^j in sum_i [x^i] W_r(x) binom(N-i,s)."""
    def term(v, j):
        # Choose j dimers. Expand (1-x^p)^(v-2j) for the monomers.
        return comb(v-j, j)*sum(
            (-1)**l * comb(v-2*j, l) * comb(N-(j+l)*p, s+v-2*j)
            for l in range(min(v-2*j, N//p-j)+1)
        )

    return [term(r, j) + (term(r-1, j) if boundary and 2*j < r else 0)
            for j in range(r//2+1)]


@lru_cache(maxsize=4096)
def mass_z(r, p, boundary):
    """Coefficients of z^j in W_r(1)."""
    return tuple(comb(r-j, j)*p**(r-2*j)
                 + (comb(r-1-j, j)*p**(r-1-2*j) if boundary and 2*j < r else 0)
                 for j in range(r//2+1))


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                out[i+j] += v*w
    return out


def residual(r, s, N, p, boundary):
    """Clear denominators and retain the entire polynomial in z."""
    a, b, c = [row_z(r+i, s+i, N, p, boundary) for i in (-1, 0, 1)]
    d, e, f = [mass_z(r+i, p, boundary) for i in (-1, 0, 1)]
    left = multiply(multiply(d, f), multiply(b, b))
    right = multiply(multiply(e, e), multiply(a, c))
    out = [s*u - (s+1)*v for u, v in zip(left, right)]
    if len(out) != 2*r:
        raise AssertionError("wrong z degree bound")
    if (b[0] and out[0] <= 0) or (sum(b) and sum(out) <= 0):
        raise AssertionError(("support check", r, s, N, p, boundary))
    return out


def differences(seq):
    """The entry of order i is Delta^i seq(0)."""
    while seq:
        yield seq[0]
        seq = [b-a for a, b in zip(seq, seq[1:])]


def transform(rows):
    """Forward differences on a list of equally long coefficient vectors."""
    return list(zip(*(differences(col) for col in zip(*rows))))


@lru_cache(maxsize=None)
def bernstein_row(degree, i):
    return tuple(comb(degree-j, i-j) for j in range(i+1))


def verify_region(r, s, boundary, q):
    degree = 4*r+2*s
    z_degree = 2*r-1
    # Only i+j<=degree can contribute. This simplex contains every
    # evaluation needed for each such forward difference at zero.
    table = []
    for y in range(degree+1):
        line = []
        for x in range(degree+1-y):
            p = 1+y+(x if q <= r else 0)
            N = q*p+x
            line.append(residual(r, s, N, p, boundary))
        table.append(transform(line))
    count = positive = 0
    for i in range(degree+1):
        column = [row[i] for row in table[:degree+1-i]]
        for j, coeff in enumerate(transform(column)):
            if not any(coeff):
                count += z_degree+1
                continue
            for l in range(z_degree+1):
                # Positive rescaling of the Bernstein coefficient on [0,1].
                value = sum(a*b for a, b in zip(coeff, bernstein_row(z_degree, l)))
                if value < 0:
                    raise AssertionError(("negative", r, s, boundary, q, i, j, l, value))
                positive += value > 0
                count += 1
    return count, positive


def verify_row(r):
    tables = total = positive = 0
    for s, boundary in product(range(max(1, r-1), r+2), range(2)):
        for q in range(r+2):
            size, good = verify_region(r, s, boundary, q)
            tables += 1
            total += size
            positive += good
    print(f"r={r:2d}  regions={tables:2d}  coefficients={total:10,}  positive={positive:10,}",
          flush=True)
    return tables, total, positive


if __name__ == "__main__":
    cases, size, pos = map(sum, zip(*(verify_row(r) for r in range(1, 11))))
    print(f"{cases} regions, {size:,} coefficients, {pos:,} positive, {size-pos:,} zero.")
