"""Finite certificates for one crossing in the weighted binomial kernel.

The leading Newton coefficient is controlled by Cassini. The immediately
preceding coefficient can have either sign. See weighted-transition.md.
"""

from math import comb

from verify_kernel import bernstein_row, multiply, row_z, transform


def determinant(r, s, p, N, check):
    e = 1-r % 2
    a, b, c = [row_z(r+i, s+i, N, p, e) for i in (-1, 0, 1)]
    u, v = multiply(b, b), multiply(a, c)
    out = tuple(s*x-(s+1)*y for x, y in zip(u+[0], v+[0]))
    if len(out) != r+1:
        raise AssertionError("weight degree")
    if check and sum(b) and sum(out) <= 0:
        raise AssertionError(("support", r, s, p, N))
    return out


def check_coeff(r, s, q, i, j, coeff, p=None):
    """j is the Newton order in p-1 in the tail. p=None means all p."""
    if q == r+1 and i >= 2*s-1:
        if i == 2*s-1:
            return 0
        expected = [0]*(r+1)
        factor = s*comb(2*s, s)
        if i == 2*s:
            if j == 0:
                expected[r] = -factor if r % 2 else factor
                if not r % 2:
                    expected[r-1] = -(2 if p is None else p+1)*factor
            elif j == 1 and not r % 2:
                expected[r-1] = -factor
        if tuple(expected) != coeff:
            raise AssertionError(("top", r, s, q, i, j, coeff, expected))
        return 0
    for l in range(r+1):
        value = sum(v*w for v, w in zip(coeff, bernstein_row(r, l)))
        if value < 0:
            raise AssertionError(("negative", r, s, q, i, j, l, value))
    return r+1


def region(r, s, q):
    tail = q == r+1
    degree = 2*r+2*s
    rows = []
    for y in range(degree+1):
        line = []
        for x in range(degree+1-y):
            p = 1+y+(0 if tail else x)
            line.append(determinant(r, s, p, q*p+x, not tail or x < 2*s-1))
        rows.append(transform(line))
    total = 0
    for i in range(degree+1):
        column = [row[i] for row in rows[:degree+1-i]]
        for j, coeff in enumerate(transform(column)):
            total += check_coeff(r, s, q, i, j, coeff)
    return total


def small_p(r, s, p):
    line = [determinant(r, s, p, (r+1)*p+x, x < 2*s-1) for x in range(2*s+1)]
    return sum(check_coeff(r, s, r+1, i, 0, coeff, p)
               for i, coeff in enumerate(transform(line)))


if __name__ == "__main__":
    tables = total = 0
    for r in range(1, 11):
        for s in range(max(1, r-1), r+2):
            for q in range(r+2):
                total += region(r, s, q)
                tables += 1
    print(f"Small indices: {tables} charts, {total:,} nonnegative coefficients.")
    tables = total = 0
    for p, stop in [(1, 23), (2, 16)]:
        for r in range(11, stop):
            for s in range(r-1, r+2):
                total += small_p(r, s, p)
                tables += 1
    print(f"Small p tails: {tables} tables, {total:,} nonnegative coefficients.")
