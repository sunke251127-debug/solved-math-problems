"""Exact certificates for the phase changes in weighted capped runs.

Uses only standard-library arithmetic. See ../weighted-caps.md.
All coefficients use the indeterminates (u, z, w) of phase.reduced.
"""

from math import comb, factorial

from chains import differences, eventual
from edges import require
from phase import Q, Poly, reduced, u, z
from rigorous import Interval, ONE, S, ZERO


def parts(q):
    raw = reduced(q)
    require(all(2 <= i <= 6*q and j <= 6 and k <= 1 for i, j, k in raw))
    require(all(c == int(c) for c in raw.values()))
    return tuple(Poly({(i-2, j, 0): c for (i, j, k), c in raw.items() if k == t})
                 for t in (0, 1))


def wide():
    # For a coefficient of u^i, sum the prefixes after substituting z=3x/2.
    # Each number in the tables is scaled by 2^6.
    table = {}
    direct = nodes = 0
    for q in range(4, 42):
        a, b = parts(q)
        require((a+b).coeff(0) == 24*z-16*z**2)
        for t, poly in enumerate((a+b, b)):
            for i in range(6*q+1):
                c = 0
                for j in range(7):
                    c += 3**j * 2**(6-j) * poly.get((i-2, j, 0), 0)
                    table[q, t, j, i] = c
                    if q < 19:
                        low = 0
                        if t == 0 and q == 4:
                            low = {3: -142, 4: 100, 5: 972, 6: 3076}.get(i, 0)
                        if t == 0 and q == 5:
                            low = {3: 20, 4: -170, 5: 246, 6: 3076}.get(i, 0)
                        require(c >= 64*low, q, t, i, j)
                        direct += 1

    for t in (0, 1):
        for j in range(7):
            def lookup(q, i):
                require(19 <= q <= 41)
                return table[q, t, j, i] if 0 <= i <= 6*q else 0

            for r in range(7):
                for h in range(-6, 12):
                    ds = differences([lookup(q, r*q+h) for q in range(19, 31)])
                    require(min(ds) >= 0, t, j, r, h)
                    nodes += len(ds)
            for r in range(6):
                grid = []
                for y in range(12):
                    grid.append(differences([lookup(19+x+y, r*(19+x+y)+12+x)
                                             for x in range(12)]))
                for i, col in enumerate(zip(*grid)):
                    ds = differences(list(col))
                    require(min(ds) >= 0 and not any(ds[12-i:]), t, j, r, i)
                    nodes += len(ds)
    print(f"z through 3/2: {direct:,} prefix bounds, {nodes:,} Newton coefficients.")


def low():
    # For q>=9 no score in these calculations can saturate the cap.
    tests = 0
    for q in range(4, 10):
        for j in range(4):
            e = int(j == 3)
            b = [eventual(j, k, q) for k in range(8-e)]
            for k in range(1, 7-e):
                s = k+e
                t = 2 if j < 2 else 1
                f = (s*b[k]**2-(s+1)*b[k-1]*b[k+1])*Q(factorial(s)**2, s*t*t)
                require(all(i <= 2*s for i, _, _ in f))
                if j == 1 and k == 1:
                    require(f.coeff(2) == Poly(Q(1, 2)))
                    continue
                slope = 3-2*z
                if j == 1 and k == 2:
                    slope, root, second = 3-Q(5, 2)*z, Q(6, 5), Q(187, 100)
                elif j == 3 and k == 1:
                    slope, root, second = 3-3*z, 1, 2
                elif q == 4:
                    root = None
                else:
                    root = Q(3, 2)
                    second = Q(5, 2)*(s-1) + (Q(21, 16), Q(9, 16), 1, Q(1, 4))[j]
                require(not f.coeff(2*s) and f.coeff(2*s-1) == slope, q, j, s)
                if root is not None:
                    val = sum(c*root**i for (_, i, _), c in f.coeff(2*s-2).items())
                    require(val == second, q, j, s, val, second)
                tests += 1
    print(f"Low scores: {tests} normalized polynomials and exceptional column II.1.")


def derivative(f, axis):
    d = {}
    for p, c in f.items():
        if p[axis]:
            h = list(p)
            h[axis] -= 1
            d[tuple(h)] = p[axis]*c
    return Poly(d)


def negative(f):
    # u=x/(6+6x), z=(2+3y)/(2+2y), homogeneous degrees U and Z.
    U = max(i for i, j, k in f)
    Z = max(j for i, j, k in f)
    for r in range(U+1):
        for s in range(Z+1):
            c = sum(v * 6**(U-i) * comb(U-i, r-i) *
                    sum(comb(j, l)*3**l*2**(Z-l)*comb(Z-j, s-l)
                        for l in range(min(j, s)+1))
                    for (i, j, _), v in f.items() if i <= r)
            require(c < 0, r, s, c)
    return (U+1)*(Z+1)


def box():
    a, b = parts(4)
    return negative(derivative(b, 1))+negative(derivative(a+b, 1)+2*u**2*b)


def window(lo, hi=None):
    if hi is None:
        hi = lo
    left, right = Q(lo)*S, Q(hi)*S
    return Interval(left.numerator//left.denominator, -(-right.numerator//right.denominator))


def value(f, t, y):
    acc = ZERO
    for i in reversed(range(max(p[0] for p in f)+1)):
        coeff = ZERO
        for j in reversed(range(7)):
            coeff = y*coeff + int(f.get((i, j, 0), 0))
        acc = t*acc + coeff
    return acc


def locate():
    a, b = parts(4)
    p = sum(u**j for j in range(4))
    r = p**2+4*z*u**2
    da, db, dr = (derivative(h, 0) for h in (a, b, r))

    def evaluate(t, y):
        root = value(r, t, y).sqrt()
        g = value(a, t, y)+root*value(b, t, y)
        v = (value(da, t, y)+root*value(db, t, y)
             + value(dr, t, y)*value(b, t, y)/(2*root))
        return g, v

    zlo, zhi = "1.34896834719741984", "1.34896834719741985"
    t0 = window("0.06836664301957957")
    g, v = evaluate(t0, window(zlo))
    # F'' >= 200 and hence min F >= F(t0) - F'(t0)^2/400.
    require((g-v**2/400).a > 0, g, v)
    require(evaluate(t0, window(zhi))[0].b < 0)
    y = window(zlo, zhi)
    tlo, thi = "0.0683666430195795", "0.0683666430195797"
    require(evaluate(window(tlo), y)[1].b < 0)
    require(evaluate(window(thi), y)[1].a > 0)
    return window(tlo, thi), y


class Jet:
    """Taylor coefficients in u and z to total order six, including factorial divisors."""

    order = 6

    def __init__(self, source):
        if isinstance(source, dict):
            self.c = source
        elif isinstance(source, Jet):
            self.c = source.c
        else:
            self.c = {(0, 0): ONE*source}

    def __getitem__(self, ij):
        return self.c.get(ij, ZERO)

    @property
    def val(self):
        return self[0, 0]

    def __neg__(self):
        return Jet({ij: -c for ij, c in self.c.items()})

    def __add__(self, other):
        result = self.c.copy()
        for ij, c in Jet(other).c.items():
            result[ij] = self[ij]+c
        return Jet(result)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        result = {}
        other = Jet(other)
        for (i, j), c in self.c.items():
            for (s, t), d in other.c.items():
                if i+j+s+t <= self.order:
                    key = i+s, j+t
                    result[key] = result.get(key, ZERO)+c*d
        return Jet(result)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(n >= 0)
        return self*self**(n-1) if n else Jet(1)

    def du(self):
        return Jet({(i-1, j): c*i for (i, j), c in self.c.items() if i})

    def dz(self):
        return Jet({(i, j-1): c*j for (i, j), c in self.c.items() if j})

    def solve(self, root):
        # Solve y^2 = self or y*self = 1 by increasing total degree.
        a = self.val.sqrt() if root else 1/self.val
        d = 1/(2*a) if root else a
        y = Jet(a)
        for h in range(1, self.order+1):
            c = y*y-self if root else y*self-1
            for i in range(h+1):
                y.c[i, h-i] = -c[i, h-i]*d
        return y

    def __truediv__(self, other):
        return self*Jet(other).solve(False)

    def __rtruediv__(self, other):
        return self.solve(False)*other


def local(t0, weight):
    t = Jet({(0, 0): t0, (1, 0): ONE})
    y = Jet({(0, 0): weight, (0, 1): ONE})
    p = 1+t+t**2+t**3
    r = p**2+4*y*t**2
    h0 = t*(p+r.solve(True))/(2*y)
    lam = 1+h0
    h = t*h0.du()/lam
    alpha = h/(1+h)

    def dt(f):
        return t*f.du()/(1+h)

    def da(f):
        return f.du()/alpha.du()

    def dz(f):
        return f.dz()-alpha.dz()*da(f)

    v = dt(alpha)
    g = alpha/v
    g2 = da(da(g)).val
    g3 = da(da(da(g))).val
    gz = dz(g).val
    cross = dz(da(g)).val
    gzz = dz(dz(g)).val
    a = alpha.val
    require((g.val-1).a <= 0 <= (g.val-1).b)
    require(da(g).val.a <= 0 <= da(g).val.b)
    # x W_x at fixed score tilt. The saturated score has one extra free run.
    ell = 1/h0
    tilt = t*lam/y
    xwx = sum(ell*t**i/y*(1+ell+i) for i in range(1, 5)) \
        + ell**2*t**4/y*(2+2*ell+4)
    results = []
    for j, boundary in enumerate((ell+1/tilt, ell*(1+tilt*ell), 1+ell, ell*(1+ell))):
        e = int(j == 3)
        amp = boundary/xwx
        m2 = da(da(amp)/amp-da(v)/(2*v))
        d = (-dt(dt(amp))/(2*v*amp)+dt(amp)*dt(v)/(2*amp*v**2)
             + dt(dt(v))/(8*v**2)-5*dt(v)**2/(24*v**3))
        b = (1+e)/v-alpha*(m2+1/(2*v**2))
        c = -alpha*(da(da(d))-da(da(1/v))/12-m2/v-1/(6*v**3)) \
            - (1+e)*(m2+1/(2*v**2))
        slope = da(b).val
        d1 = (-2*b.val/g2).sqrt()
        center = -(slope+g3*d1**2/6)/g2
        shift = -b.val/gz
        line = slope+cross*shift
        bottom = c.val+dz(b).val*shift+gzz*shift**2/2-line**2/(2*g2)
        results.append((b.val, d1, center, shift, -line/g2, bottom, slope, c.val))
    return (a, g2, g3, gz, cross, gzz), results


def check_intervals():
    # The interval tests are integer comparisons against rounded decimal centers.
    def check(x, center, radius):
        lo, hi = Q(center)-radius, Q(center)+radius
        require(lo*S < x.a and x.b < hi*S, center, x)

    params, rows = local(*locate())
    check(params[0], "0.053188905405215", Q(1, 10**15))
    for v, c in zip(params[1:], ("7.928785796", "273.638230045", "-0.124807099",
                                 "-1.964012144", "0.022234281")):
        check(v, c, Q(1, 10**8))
    centers = (
        "-.078727772 .140920974 1.062743341 -.630795627 1.020718487 -2.2964172 -9.3319485 1.3594757",
        "-.030217255 .087305008 1.305821820 -.242111665 1.289691861 -3.9263354 -10.7012008 2.4649926",
        "-.051100147 .113533161 1.233809052 -.409433014 1.206531814 -2.9531479 -10.3704637 2.5414436",
        "-.002589629 .025558210 .476887531 -.020749053 .475505188 -4.9522814 -3.8109302 -4.1124344",
    )
    for row, target in zip(rows, centers):
        for i, (v, c) in enumerate(zip(row, target.split(), strict=True)):
            check(v, c, Q(1, 10**(8 if i < 5 else 6)))
    print("Interior tangency, density, five derivatives and 32 finite-row constants certified.")
    a, g2, _, gz, _, _ = params
    for r, target in zip(rows, ("-25.637898", "-26.722045", "-26.868777", "-9.152011")):
        b, _, _, _, _, bottom, slope, _ = r
        check((b+a*slope)/(g2*a**2), target, Q(1, 10**6))
        require((bottom+g2/8).b < 0 and (a*b+g2*a**4/8).b < 0)
        require((-a*b).a > window("0.000137").b and gz.b < 0)
    require((g2*a**4/8).b < window("0.000008").a)
    print("Cutoff comparison and all four minimizing length shifts enclosed.")


if __name__ == "__main__":
    wide()
    low()
    print(f"Four-pattern monotonicity verified by {box()} strict coefficients.")
    check_intervals()
