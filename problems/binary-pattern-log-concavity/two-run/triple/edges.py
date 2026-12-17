"""Newton certificates for both edges of the three-pattern theorem."""

# In order: 10/up, 01/down, 01/up, 10/down. Here the last gap uses k+2.
BOUNDS = ((500025, 528529), (5299, 5808), (222, 275), (92, 143))
WITNESSES = ((29, 2), (14, 2), (12, 2), (14, 2))
LIMIT = 256


def require(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def polynomials(mmax):
    """T_m = [x^m] 1/(1-(2+y+y^2+y^3)x+(1+y+y^2)x^2)."""
    rows = [[1]]
    for m in range(1, mmax+1):
        v = [0]*(3*m+1)
        for i, a in enumerate(rows[-1]):
            v[i] += 2*a
            v[i+1] += a
            v[i+2] += a
            v[i+3] += a
        if m > 1:
            for i, a in enumerate(rows[-2]):
                v[i] -= a
                v[i+1] -= a
                v[i+2] -= a
        rows.append(v)
    return rows


def access(rows, j):
    def t(m, k):
        return rows[m][k] if m >= 0 and 0 <= k <= 3*m else 0

    def coeff(m, k):
        if j == 0:
            return (t(m, k) + t(m-1, k-1) + t(m-1, k-2)
                    - t(m-2, k) - t(m-2, k-1))
        if j == 1:
            return t(m, k) + t(m, k-1) - t(m-1, k)
        if j == 2:
            return t(m, k) - t(m-1, k)
        return t(m, k)
    return coeff


def differences(values, certificate):
    """Positive constant and nonnegative higher Newton coefficients."""
    size = len(values)
    require(values[0] > 0, certificate, 0)
    for i in range(1, size):
        values = [a-b for a, b in zip(values[1:], values)]
        require(values[0] >= 0, certificate, i)
    return size


def verify(rows, j):
    coeff = access(rows, j)
    num, den = BOUNDS[j]
    shift, degree = int(j == 1), int(j == 3)
    ties = []
    low = high = 0

    def gap(m, k):
        x, y, z = coeff(m+1, k-1), coeff(m, k), coeff(m-1, k+1)
        require(y > 0, j, m, k, "center")
        a = den*(k+1+degree)
        return (a-num)*y*y-a*x*z

    for k in range(1, LIMIT):
        start = (k-shift+2)//3
        base = max(2, start, 48 if k <= 3 else 0)
        for m in range(start, base):
            delta = gap(m, k)
            require(delta >= 0, j, m, k)
            if not delta:
                ties.append((m+k+int(j != 2), k))
        low += differences([gap(base+i, k) for i in range(2*(k+degree)+1)],
                           (j, "low", k))
    require(ties == [WITNESSES[j]], j, ties)

    # k >= LIMIT, 3m-k < LIMIT. At deficit <4 the right neighbor vanishes.
    # The stronger bound G-hat > 1 is useful for the cutoff theorem.
    num = den
    for d in range(4, LIMIT+shift):
        start = (LIMIT+d-shift+2)//3
        require(start >= 3, start)
        high += differences([gap(m, 3*m+shift-d) for m in range(start, start+2*d+2)],
                            (j, "high", d))
    print(f"Model {j+1}: {low:,} low and {high:,} high coefficients."
          f" Unique tie at {ties[0]}.", flush=True)
    return low+high


if __name__ == "__main__":
    table = polynomials(3*LIMIT)
    print(f"Edges: {sum(verify(table, j) for j in range(4)):,} Newton coefficients.")
