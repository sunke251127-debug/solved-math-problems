"""Sharp columns of the three-pattern models by Newton sign variation."""

from argparse import ArgumentParser
from fractions import Fraction
from functools import cache

from edges import BOUNDS, WITNESSES, LIMIT, access, polynomials, require


def tilings(n):
    """H_i of (1) in triple-sharp.md, truncated above degree n."""
    data = [[1]]
    for i in range(1, n+1):
        v = [0]*(min(2*i, n)+3)
        for a, b in enumerate(data[i-1]):
            v[a] += b
            v[a+1] += b
            v[a+2] += b
        if i >= 2:
            for a, b in enumerate(data[i-2]):
                v[a+1] += b
        data.append(v[:-2])
    return data


def array_entry(data, j, k):
    # Expand [y^k] S_m in binom(m, i) and binom(m-1, i).
    f = [0]*(k+2)
    g = [0]*(k+2)
    for i in range(k+1):
        for shift in (0, 1, 2):
            d = k-shift-i
            if 0 <= d < len(data[i]):
                u = data[i][d]
                if shift == 0:
                    f[i] += u
                    if j == 3:
                        f[i+1] += u
                if shift == 1 and j == 1:
                    f[i] += u
                    f[i+1] += u
                if shift <= 1 and j == 0:
                    g[i] += u
                if shift == 2 and j == 0:
                    f[i+1] += u
    # Convert both sums into one expansion at m-1.
    return [g[i]+f[i]+(f[i+1] if i+1 < len(f) else 0) for i in range(k+2)]


def evaluate(a, m):
    # m>=1. Consecutive binomial coefficients by exact division.
    total, c = 0, 1
    for i, x in enumerate(a):
        total += c*x
        c = c*(m-1-i)//(i+1)
    return total


def variation(values):
    signs = []
    while values:
        if values[0]:
            bit = values[0] > 0
            if not signs or bit != signs[-1]:
                signs.append(bit)
        values = [b-a for a, b in zip(values, values[1:])]
    return signs


def fixed(data, table, j, k):
    require(k >= 3, k)
    scale = k+1+int(j == 3)
    cf = access(table, j)
    top = (k-int(j == 1)+2)//3
    base = max(2, top)
    left, middle, right = [array_entry(data, j, u) for u in (k-1, k, k+1)]

    @cache
    def ratio(m):
        x = evaluate(left, m+1)
        y = evaluate(middle, m)
        z = evaluate(right, m-1)
        return x*z, y*y

    def increasing(m):
        a, b = ratio(m)
        c, d = ratio(m+1)
        return c*b > a*d

    # This search proposes a maximum. Only the certificate below proves it.
    mid = max(base, 54*k + (-48, -67, -58, -22)[j])
    lo, hi = max(base, mid-8), mid+8
    while lo > base and not increasing(lo):
        lo = max(base, lo//2)
    while increasing(hi):
        hi *= 2
    while lo < hi:
        u = (lo+hi)//2
        if increasing(u):
            lo = u+1
        else:
            hi = u
    m = lo
    num, den = ratio(m)
    require(m > base and num > 0 and den > 0, j, k, m)

    def delta(a):
        x, y = ratio(a)
        return num*y-den*x

    require(delta(m) == 0 and min(delta(m-1), delta(m+1)) > 0, j, k, m)

    def check(a):
        return num*cf(a, k)**2-den*cf(a+1, k-1)*cf(a-1, k+1)

    for a in range(top, base+1):
        require(check(a) > 0, j, k, a)
    degree = 2*(k+int(j == 3))
    values = [2*check(a)-1 for a in range(base, base+degree+1)]
    require(variation(values) == [True, False, True], j, k, m)
    return Fraction(scale*(den-num), den), m+k+int(j != 2)


def choose_column(j, cutoff, degree=False):
    """Zero-based model number. Return the minimizing column for the tail."""
    if j not in range(4) or cutoff < 1:
        raise ValueError("expected a positive cutoff and one of four models")
    if cutoff == 1:
        return 2
    if j == 1 and cutoff == 5:
        return 6
    if cutoff == 4 and (j == 2 or (j == 3 and degree)):
        return 5
    return cutoff


def verify():
    table = polynomials(3*LIMIT)
    data = tilings(LIMIT+1)
    for j in range(4):
        vals = {k: fixed(data, table, j, k) for k in range(3, LIMIT+1)}
        # Check the actual tail minima all the way through the first
        # column of the region treated by the refined analytic estimate.
        for degree in (False, True):
            compare = {2: Fraction(*BOUNDS[j])}
            compare.update({k: x for k, (x, _) in vals.items()})
            if not degree and j == 3:
                compare = {k: x*Fraction(k+1, k+2) for k, x in compare.items()}
            best = LIMIT
            for k in range(LIMIT-1, 1, -1):
                require(compare[k] != compare[best], j, degree, k, best)
                if compare[k] < compare[best]:
                    best = k
                require(best == choose_column(j, k, degree), j, degree, k, best)
            require(best == choose_column(j, 1, degree), j, degree)
            drops = [k for k in range(2, LIMIT) if compare[k] > compare[k+1]]
            print(f"Model {j+1}, {'degree' if degree else 'original'} scale,"
                  f" drops after {drops}.", flush=True)
        from large import large_column
        require(large_column(j, LIMIT) == vals[LIMIT], "two-length boundary", j)
    print("All 1,016 fixed-column certificates through k=256 verified.")


def optimum(j, cutoff, degree=False):
    """Return a sharp rational constant and one minimizing (n,k)."""
    k = choose_column(j, cutoff, degree)
    if k == 2:
        value, n = Fraction(*BOUNDS[j]), WITNESSES[j][0]
    elif k < LIMIT:
        value, n = fixed(tilings(k+1), polynomials(3*k+6), j, k)
    else:
        from large import large_column
        value, n = large_column(j, k)
    if not degree and j == 3:
        value *= Fraction(k+1, k+2)
    return value, n, k


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--model", type=int, choices=(1, 2, 3, 4), default=1)
    parser.add_argument("--degree", action="store_true", help="use G-hat")
    parser.add_argument("--cutoff", type=int, help="solve one cutoff, otherwise verify")
    args = parser.parse_args()
    if args.cutoff is None:
        verify()
    else:
        from decimal import Decimal
        result, n, k = optimum(args.model-1, args.cutoff, args.degree)
        print("Attained at n =", n, "and k =", k)
        print("Exact minimum =", Decimal(result.numerator), "/", Decimal(result.denominator))
