"""Rational certificates for the limiting return roots and their lattice corrections."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial
from pathlib import Path

UNIT = 10**65
OUT = 10**300
PARTIALS = ("", "u", "l", "v", "uu", "ul", "uv", "ll", "lv", "vv")


class Box:
    """Closed rational enclosure. No floating-point calculations."""
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        assert self.lo <= self.hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        values = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Box(min(values), max(values))

    def __truediv__(self, positive):
        assert positive.lo > 0
        return self * Box(1/positive.hi, 1/positive.lo)

    def small(self, scale):
        return max(abs(self.lo), abs(self.hi))*scale < 1


def partitions(word):
    for mask in product((0, 1), repeat=len(word)):
        yield tuple("".join(c for c, b in zip(word, mask) if b == j) for j in (0, 1))


def mul(left, right):
    """Leibniz rule, twice for each repeated derivative."""
    return {w: sum((left[a] * right[b] for a, b in partitions(w)), Box(0))
            for w in PARTIALS}


def falling(d, a):
    return factorial(a)*comb(d, a)


def symmetric(d, a):
    """Elementary symmetric sum on 0,...,d-1."""
    return (1, comb(d, 2), 2*comb(d, 3) + 3*comb(d, 4))[a]


def row(i, u, lam):
    """Normalized direction I, i=r+d and l=i-1. Both intervals in UNIT ticks."""
    top = u[0]//UNIT
    assert top == u[1]//UNIT and top*UNIT < u[0] and 2*top+1 < i
    size = 2*i-1
    common = factorial(size) * UNIT**size

    @lru_cache(None)
    def power(shift, d):
        return tuple((x-shift*UNIT)**d for x in u)

    def partial(word):
        a, b, c = map(word.count, "ulv")
        lo, hi = 0, 0
        for g in range(b, top+1):
            h = size - 2*g - a - c
            base = falling(g, b)*factorial(c) * UNIT**(size-h-g+b)
            for mark in range(min(1, c)+1):
                q = i - mark - 2*g
                d = size - mark - 2*g
                f = base * (factorial(size)//factorial(d)) * comb(i-mark-g, g)
                f *= (-1)**(c-mark) * symmetric(d, c-mark) * falling(d-c+mark, a)
                low, high = 0, 0
                for t in range(top-g+1):
                    coef = (-1)**t * comb(q, t)
                    x, y = power(g+t, h)
                    if coef < 0:
                        x, y = y, x
                    low += coef*x
                    high += coef*y
                ends = [f*x*z**(g-b) for x in (low, high) for z in lam]
                lo += min(ends)
                hi += max(ends)
        return Box(Q(lo*OUT//common, OUT), Q(-((-hi*OUT)//common), OUT))

    data = {w: partial(w) for w in PARTIALS}
    assert data[""].lo > 0
    return data


def reference(j, lam, single):
    def partial(word):
        if "u" in word or "v" in word:
            return Box(0)
        b = len(word)
        def at(z):
            if single:
                return falling(j, b)*Q(z, UNIT)**(j-b)
            return sum(comb(j-g, g)*falling(g, b)*Q(z, UNIT)**(g-b)
                       for g in range(b, j//2+1))
        return Box(at(lam[0]), at(lam[1]))
    return {w: partial(w) for w in PARTIALS}


def polynomial(k, x, y, du=0, dl=0):
    """F/T=G-O_j, with common positive denominator T."""
    u, lam = (x-du, x+du), (y-dl, y+dl)
    j = k + 1 - k % 2
    a, b, c = [row(i, u, lam) for i in range(k, k+3)]
    weights = reference(j, lam, False)
    power = reference(j, lam, True)
    square = mul(b, b)
    adjacent = mul(a, c)
    ref = mul(weights, weights)
    rhs = mul(power, square)
    base = mul(ref, square)
    left = mul(ref, adjacent)
    e = (k+1)*(j+2)
    f = {w: Box(e-j-1)*base[w] - Box(e)*left[w] + Box((j+1)**2)*rhs[w]
         for w in PARTIALS}
    return f, {w: Box(j+2)*base[w] for w in PARTIALS}


def enclose(k, x, y):
    assert 116 <= k <= 123 and 3*k*UNIT < 16*x and 64*x < 15*k*UNIT
    assert 200*UNIT < y < 225*UNIT
    f, t = polynomial(k, x, y)
    value = f[""]/t[""]
    gradient = (f["u"] - value*t["u"])/t[""]
    assert value.small(10**60) and gradient.small(10**60)
    # Strong convexity in u and the transverse derivative give both errors.
    excess = Q(k*k, 70*10**120)
    drift = 1000*(Q(1, 10**60) + excess)
    assert drift < Q(1, 10**56)
    assert (excess + Q(12, 10**4)*drift) * Q(2*k*k, 35) < Q(1, 10**54)
    du, dl = UNIT//10**27, UNIT//10**56
    f, _ = polynomial(k, x, y, du, dl)
    c1 = -f["v"]/f["l"]
    d1 = -(f["uv"] + c1*f["ul"])/f["uu"]
    denominator = Box(2)*f["l"]
    c2 = (d1*d1*f["uu"] - f["vv"] - Box(2)*c1*f["lv"] - c1*c1*f["ll"])/denominator
    rho = f["uu"]/denominator
    assert c1.hi < 0 and rho.lo > 0
    return (Box(Q(x-du, UNIT), Q(x+du, UNIT)), Box(Q(y-dl, UNIT), Q(y+dl, UNIT)),
            c1, d1, c2, rho)


def digits(box, n):
    unit = 10**n
    i = box.lo*unit//1
    assert Q(i, unit) < box.lo <= box.hi < Q(i+1, unit)
    return ("-" if i < 0 else "") + f"{abs(i)//unit}.{abs(i)%unit:0{n}d}"


def main():
    seeds = [list(map(int, s.split())) for s in
             Path(__file__).with_name("two_seeds.txt").read_text().splitlines()]
    assert [s[0] for s in seeds] == list(range(116, 124))
    print("K u lambda c1 d1 c2 rho (each displayed value < exact < displayed + 1 ulp)")
    for k, x, y in seeds:
        data = enclose(k, x, y)
        print(k, *(digits(v, n) for v, n in zip(data, (23, 36, 10, 10, 5, 10))), flush=True)
    print("PASS eight limiting contacts, first and second derivatives, lattice term")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main()
