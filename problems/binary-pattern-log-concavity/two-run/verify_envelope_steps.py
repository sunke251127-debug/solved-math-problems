"""Rational certificates for infinitely many switches at a finite activity.

The forward differences certify arbitrary extra lengths, and exact polynomial
identities reduce the remaining direction to one real root. See envelope-steps.md.
"""
from fractions import Fraction
from math import comb, factorial, prod

from verify_envelope_minimum import differences, extrema, limit


def entries(t, p, n):
    """Three rows at n-1,n,n+1, each evaluated at the vertices."""
    d = 3 if t == 2 else 4

    def term(q, j):
        return sum((-1)**i*comb(q, i)*comb(j-i*p+q+d-1, q+d-1)
                   for i in range(q+1) if j >= i*p)

    def at(j):
        a = term(t, j)
        b = term(t-2, j-p+2)
        if t == 2:
            return (a, a+9*b)
        return (a, a+18*b, a+18*b+81*term(0, j-2*p+4))

    x, y, z = (at(j) for j in (n-1, n, n+1))
    return tuple(2*y[i]*y[j]-x[i]*z[j]-z[i]*x[j]
                 for i in range(len(x)) for j in range(i+1))


def forward(rows):
    x = []
    while rows:
        x.append(rows[0])
        rows = [tuple(v-u for u, v in zip(a, b)) for a, b in zip(rows, rows[1:])]
    return x


def check_groups(cut):
    total = 0
    for t in (2, 4):
        degree = 8 if t == 2 else 14
        for m in range(t+1):
            def evaluate(a, b):
                p = (a+b+1) if m < t else b+2
                n = m*p+a-t-1
                if n < 1 or p < 2:
                    # Only isolated points or a whole empty fixed-a strip.
                    assert (a < cut and b < cut) or m == 0 and a < cut
                    return (0,)*(3 if t == 2 else 6)
                return entries(t, p, n)

            size = cut+degree+1
            values = []
            for a in range(size):
                line = [evaluate(a, b) for b in range(size)]
                values.append(line[:cut]+forward(line[cut:]))
            for b in range(size):
                line = [row[b] for row in values]
                for a, entry in enumerate(line[:cut]+forward(line[cut:])):
                    assert min(entry) >= 0, (t, m, a, b, entry)
                    total += len(entry)
    return total


def coeff(values):
    """Recover ascending power coefficients from values at 0,1,..."""
    out = [Fraction(0)]*len(values)
    basis = [1]
    for i, d in enumerate(differences(values)):
        for j, c in enumerate(basis):
            out[j] += Fraction(c*d, factorial(i))
        basis = [b-i*a for a, b in zip(basis+[0], [0]+basis)]
    return out


def polynomial(f, dx, dz):
    samples = [coeff([f(x, z) for x in range(dx+1)]) for z in range(dz+1)]
    return [coeff(list(row)) for row in zip(*samples)]


def evaluate(a, z):
    return sum(c*z**i for i, c in enumerate(a))


def derivative(a):
    return [i*v for i, v in enumerate(a) if i]


def positive(a):
    """Check positivity on [44/10,45/10], including both endpoints."""
    d = len(a)-1
    # Substitute z=(44+45t)/(10+10t) and clear the denominator.
    return min(coeff([sum(v*(44+45*t)**i*(10+10*t)**(d-i)
                          for i, v in enumerate(a)) for t in range(d+1)])) > 0


def triple(x, z, d):
    n = x+5+d
    return [sum(comb(j-i, i)*z**i*comb(n-j+i, j+d)
                for i in range(j//2+1)) for j in (2, 3, 4)]


def margin(x, z):
    a, b, c = triple(x, z, 0)
    return 3*b*b-2*a*c


def S(x, z):
    return (2*z+1)*x+8*z


def T(x, z):
    a = (x+5)*z+x+2
    b = (x+3)*(x+4)*z*z+3*(x-1)*(x+3)*z+(x-1)*(x-2)
    return x*(x+4)*a*b


def step(x, z):
    return (x+4)*S(x+1, z)**2*T(x, z)-(x+1)*S(x, z)**2*T(x+1, z)


def check_switch():
    # Type III for k=3. Each coefficient in x=n-5 is strictly positive.
    assert all(positive(c) for c in polynomial(margin, 6, 3))

    # Check the type IV ratio as a polynomial identity, degrees <= (13,5).
    for x in range(14):
        for z in range(6):
            a, b, c = triple(x, z, 1)
            assert 5*a*c*prod(x+i for i in (1, 2, 3))*S(x, z)**2 == 4*T(x, z)*b*b
    rows = polynomial(step, 8, 5)
    assert not any(rows[7]+rows[8])
    lead = rows[6]
    assert lead == [-3, -22, -62, -70, -16, 8]
    assert positive(derivative(lead))
    for row in rows[:6]:
        c = [-b for b in row]
        assert positive(c)
        # Positive L'c-Lc' on the entire closed interval.
        assert positive(coeff([evaluate(derivative(lead), i)*evaluate(c, i)
                               -evaluate(lead, i)*evaluate(derivative(c), i) for i in range(10)]))
    lo, hi = map(Fraction, ("4.413436023838113", "4.413436023838114"))
    assert evaluate(lead, lo) < 0 < evaluate(lead, hi)
    assert limit("IV", 1, 3, Fraction(22, 5)) == Fraction(-122348, 60025) < -2

    # Independent integer optimization and the sextic sign test must agree.
    assert extrema("IV", 1, 3, Fraction(22, 5))[1] == []
    for weight, n in (("4.5", 283), ("4.42", 3642), ("4.4134361", 313293239),
                      ("4.41343602383812", 3534123909962772)):
        z = Fraction(weight)
        assert step(n-7, z) < 0 < step(n-6, z)
        best, intervals = extrema("IV", 1, 3, z)
        assert intervals == [(n, n)] and best < limit("IV", 1, 3, z)
        if weight == "4.5":
            assert best == Fraction(-125649346850, 59373120667)
    print("All six coefficient and crossing signs certified. Four exact minimizing lengths agree.")


def check_calculator():
    from sharp_bound import column_candidates, sharp
    from verify_envelope import exact
    for p in (1, 2, 5, 20):
        for k in range(1, 32):
            for z in map(Fraction, ("0", "1/3", "1", "9/2", "100")):
                bound = exact(p, z, k)
                assert min(column_candidates(p, k, z)) == bound
                if z <= Fraction(9, 2) and not (p == 1 and k in (2, 3) and z > 4):
                    assert sharp(p, k, z) == (bound, [])
    for k in (2, 3):
        assert sharp(1, k, "4.4") == (Fraction(-122348, 60025), [])
        assert sharp(1, k, "4.41343602383812")[1] == [(3534123909962772, 3534123909962772)]
    for p, k in ((2, 2), (1, 6)):
        assert sharp(p, k, "4.42") == (exact(p, Fraction("4.42"), k), [])
    for args in [(0, 2, 1), (1, 0, 1), (1, 2, -1), (2, 2, "4.51"), (1, 6, "4.51")]:
        try:
            sharp(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    print("620 closed-sum checks, two global regimes and input ranges verified.")


def check_separation():
    """Extra check from overlapping-hit counts, independent of the sign proof."""
    from verify_dimer import rows, evaluate
    from verify_wide import TYPES
    checked = 0
    weights = [Fraction(s) for s in ("4.4", "4.413436", "4.45", "4.5")]
    for base, bit, _, _, extra in TYPES:
        for p in (1, 2, 3, 4, 5, 6, 8, 11, 14, 17, 27, 50):
            pattern = bit+str(1-int(bit))*(p+1)
            for hist in rows(base, pattern, 72):
                for z in weights:
                    row = evaluate(hist, 72, z.numerator, z.denominator)
                    for k in range(2, len(row)-1):
                        if not row[k] or (extra == 1 and p == 1 and k == 3):
                            continue
                        assert (k+3)*row[k]**2 > (k+1)*row[k-1]*row[k+1]
                        checked += 1
    print(f"{checked:,} independent separation checks using a suffix automaton.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    number = check_groups(6)
    print(f"{number:,} nonnegative forward differences and values for the two smoothing factors.")
    check_switch()
    check_calculator()
    check_separation()
