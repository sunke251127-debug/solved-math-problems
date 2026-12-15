"""Finite certificates for a chain of any length q>=4. See ../chains.md."""

from itertools import product
from math import factorial, prod
from phase import Poly, Q, reduced, u, z
from edges import require


def differences(row):
    first = []
    while row:
        first.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    return first


def interior():
    # For each u-coefficient in a+b and b, check all partial sums in z.
    values = {}
    small = charts = 0
    for q in range(4, 42):
        f = reduced(q)
        require(f.coeff(2, 0)+f.coeff(2, 1) == 24*z-16*z**2)
        require(all(i <= 6*q and j <= 6 and k <= 1 for i, j, k in f))
        for b in (0, 1):
            for i in range(6*q+1):
                partial = 0
                for j in range(7):
                    partial += f.get((i, j, 1), 0)
                    if not b:
                        partial += f.get((i, j, 0), 0)
                    values[q, b, j, i] = partial
                    if q < 19:
                        require(partial >= 0, q, b, j, i)
                        small += 1

    def lookup(q, i, b, j):
        require(19 <= q <= 41)
        if i < 0 or i > 6*q:
            return 0
        return values[q, b, j, i]

    for b in (0, 1):
        for j in range(7):
            for r in range(7):
                for offset in range(-6, 12):
                    v = [lookup(q, r*q+offset, b, j) for q in range(19, 31)]
                    require(min(differences(v)) >= 0, b, j, r, offset)
                    charts += 12
            for r in range(6):
                grid = []
                for y in range(12):
                    row = []
                    for x in range(12):
                        q = 19+x+y
                        row.append(lookup(q, r*q+12+x, b, j))
                    grid.append(differences(row))
                for i, col in enumerate(zip(*grid)):
                    ds = differences(col)
                    require(min(ds) >= 0, b, j, r, i)
                    require(not any(ds[12-i:]), "degree", b, j, r, i)
                    charts += 12
    print(f"All caps: {small:,} small partial sums and {charts:,} Newton coefficients.")


def eventual(j, k, q):
    """Low-score polynomial. The first variable in Poly is now n."""
    prefixes = (((0, 1, 0), (-1, 0, 0)), ((0, 1, 0), (1, 2, 0)),
                ((0, 0, 1),), ((0, 1, 1),))
    result = Poly(0)
    for offset, r, v in prefixes[j]:
        target = k-offset

        def terms(remaining, blocks, saturated):
            if remaining == 0:
                degree = blocks+r+saturated+v-1
                require(degree >= 0)
                a = u-target-blocks-r
                yield z**(target-blocks)*prod(a+i for i in range(1, degree+1))*Q(
                    1, factorial(degree))
            for i in range(1, min(remaining, q)+1):
                yield from terms(remaining-i, blocks+1, saturated+int(i == q))
        result += sum(terms(target, 0, 0))
    return result


def small_columns():
    for q in (4, 5, 6):
        for j in range(4):
            e = int(j == 3)
            b = [eventual(j, k, q) for k in range(5-e)]
            for k in range(1, 4-e):
                s = k+e
                C = 2 if j <= 1 else 1
                f = (s*b[k]**2-(s+1)*b[k-1]*b[k+1])*Q(factorial(s)**2, s*C*C)
                if (j, k) == (1, 1):
                    require(f.coeff(2) == Poly(Q(1, 2)))
                    continue
                value = 3-2*z
                if (j, k) == (1, 2):
                    value = 3-z*Q(5, 2)
                if (j, k) == (3, 1):
                    value = 3*(1-z)
                    require(sum(f.coeff(2).values()) == 2)
                require(not f.coeff(2*s) and f.coeff(2*s-1) == value, j, k, q)
    print("Low columns of all four families verified, including the z=1 endpoint.")


def counts(q, n, weight=1):
    """T is recorded by ordinary length and score, before the m=n-k substitution."""
    T = [[0]*(n+2) for _ in range(n+1)]
    T[0][0] = 1
    rows = [[[0]*(n+1) for _ in range(n+1)] for _ in range(4)]
    powers = [weight**i for i in range(q)]
    for a in range(1, n+1):
        for k in range(a):
            c = 2*T[a-1][k]-(T[a-2][k] if a >= 2 else 0)
            for i in range(1, min(a-1, k, q)+1):
                c += powers[i-1]*T[a-i-1][k-i]
                if i < q and a >= i+2:
                    c -= powers[i-1]*T[a-i-2][k-i]
            T[a][k] = c
        for k in range(a):
            left = T[a-1][k]-(T[a-2][k] if a >= 2 else 0)
            rows[0][a][k] = (left+T[a][k+1]-2*T[a-1][k+1]
                             +(T[a-2][k+1] if a >= 2 else 0))
            rows[1][a][k] = left+(T[a-2][k-1] if a >= 2 and k >= 1 else 0)
            rows[2][a][k] = T[a][k]-T[a-1][k]
            rows[3][a][k] = T[a-1][k]
    return rows


def spellings(j, q):
    base = "10" if j in (0, 3) else "01"
    a, b = "01" if j in (0, 2) else "10"
    for choices in product((0, 1), repeat=q-1):
        r = s = 1
        extra = []
        for step in choices:
            r += step
            s += 1-step
            extra.append(a*r+b*s)
        yield base, extra


def check():
    total = 0
    for q in range(4, 8):
        w = Q(1, 2)
        data = counts(q, 10, w)
        for j in range(4):
            for base, extra in spellings(j, q):
                for n in range(1, 11):
                    row = [0]*11
                    for bits in product("01", repeat=n-1):
                        word = "".join(bits)+"1"
                        hits = sum(word.startswith(p, i) for p in extra for i in range(n))
                        row[word.count(base)+hits] += w**hits
                        total += 1
                    require(row == data[j][n], q, j, n, extra)
    print(f"Nested thresholds: {total:,} weighted literal word checks.")
    tests = 0
    for q in (*range(4, 21), 32, 64, 150):
        rows = counts(q, 150)
        for j in range(4):
            for n, a in enumerate(rows[j][1:], 1):
                d = (q, q-1, 0, q)[j]
                top = (q*n-d)//(q+1)
                require(sum(a) == 2**(n-1), q, j, n)
                require(all(c > 0 for c in a[:top+1]) and not any(a[top+1:]), n, q, j)
                for k in range(1, top+1):
                    s = k+int(j == 3)
                    require(s*a[k]**2 > (s+1)*a[k-1]*a[k+1], n, k, q, j)
                    tests += 1
    print(f"Unit-weight row checks: {tests:,} positions through n=150.")


if __name__ == "__main__":
    interior()
    small_columns()
    check()
