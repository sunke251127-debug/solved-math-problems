"""Exact checks of shifted fixed-score limits for mixed tuples.

These finite tests check the exponential identities, parity decisions
(including cancellations) and the coefficient of 1/n at selected columns.
The estimates for unbounded k and n are proved in sums-fixed.md.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial
from typing import NamedTuple


class Type(NamedTuple):
    model: int
    p: int
    rho: Q
    s: int = 1
    a: Q = Q(1)

    @property
    def shift(self):
        return int(self.model == 4)

    @property
    def d(self):
        return self.p/(1-self.rho)

    @property
    def z(self):
        return self.rho*self.d**2

    @property
    def beta(self):
        b = (self.p+1-self.d)/(self.p+1+self.rho*self.d)
        return (self.rho*b, -b, self.rho, Q(-1))[self.model-1]

    @property
    def amplitude(self):
        if self.model == 4:
            return 1/((1+self.rho)*self.d*self.s*self.a)
        return (self.p+1 if self.model == 1 else 1)/(1+self.beta)

    @property
    def c(self):
        p, d = self.p, self.d
        return (d**3+p*p*d*d/2+self.z*p*d)/(2*d-p)


def moments(t, stop):
    """H_i(1), H_i'(1) from the tiling recurrence.
    The second component is a length moment, not a derivative in z.
    """
    out = [(Q(1), Q(0))]
    last, w = 0, 0
    p, z = t.p, t.z
    assert 0 < z <= 1 and t.s >= 1 and t.a > 0
    for _ in range(stop):
        a, b = out[-1]
        out.append((p*a+z*last, p*b+p*(p+1)*a/2+z*(p*last+w)))
        last, w = a, b
    return out


def series(t, stop):
    """The leading and first correction coefficients from binomial sums."""
    h = moments(t, stop+1)
    ans = []
    for j in range(stop+1):
        r = j+(t.model == 1)
        l = j+t.shift
        mass, idx = h[r]
        delta = int(t.model in (1, 2))
        if delta and r:
            mass += h[r-1][0]
            idx += h[r-1][1]
        # Remove the constant factor (s*n)**shift from each row.
        c = (t.a*t.s)**j/factorial(l)
        ans.append((c*mass, -c*l*(idx+(delta+Q(l-1, 2))*mass)/t.s))
    return ans


def multiply(seq, stop):
    a = [(1, 0)]+[(0, 0)]*stop
    for t in seq:
        b = series(t, stop)
        c = [(0, 0)]*(stop+1)
        for i, (u, v) in enumerate(a):
            if u:
                for j, (x, y) in enumerate(b[:stop+1-i]):
                    f, g = c[i+j]
                    c[i+j] = f+u*x, g+u*y+v*x
        a = c
    return a


def exponentials(seq):
    """Collect equal subset sums as the factors are multiplied."""
    d = sum(t.s*t.a*t.d for t in seq)
    e = {Q(1): Q(1)}
    prefactor = Q(1)
    for t in seq:
        x = (1+t.rho)*t.s*t.a*t.d/d
        r = defaultdict(Q, e)
        for u, v in e.items():
            r[u-x] += v*t.beta
        e = {u: v for u, v in r.items() if v}
        prefactor *= t.amplitude
    assert e[1] == 1 and all(-1 < u <= 1 for u in e)
    return e, d, prefactor


def groups(e, parity):
    """Parity of the shifted index, with exponent one less than that index."""
    w = defaultdict(Q)
    for (u, b), (v, c) in combinations(e.items(), 2):
        z = u*v
        if z:
            w[abs(z)] += b*c*(u-v)**2*(-1 if z < 0 and parity == 0 else 1)
    return {x: v for x, v in w.items() if v}


def check_tuple(seq, stop=11):
    a = multiply(seq, stop+1)
    shift = sum(t.shift for t in seq)
    e, d, prefactor = exponentials(seq)
    q = [sum(b*u**j for u, b in e.items()) for j in range(shift+stop+2)]
    assert all(t == 0 for t in q[:shift])
    for k, (v, _) in enumerate(a):
        j = k+shift
        assert v == prefactor*d**j*q[j]/factorial(j) > 0
    for k in range(1, stop+1):
        j = k+shift
        det = q[j-1]*q[j+1]-q[j]**2
        if j > 1:
            assert det == sum(b*x**(j-1) for x, b in groups(e, j % 2).items())
        assert 1-j*det/q[j]**2 == (j+1)*(1-a[k-1][0]*a[k+1][0]/a[k][0]**2)
    return stop+2


def check_phase():
    count = 0
    for m, v, rho in product(range(1, 11), range(1, 5), (Q(1, 5), Q(1, 3), Q(3, 8))):
        t = Type(v, 1, rho)
        e, _, _ = exponentials([t]*m)
        mu = 1-(1+rho)/m
        L = max(mu, rho)
        for parity in (0, 1):
            l = (parity+m*t.shift) % 2
            g = groups(e, l)
            lead = Q(0)
            if m > 1 and mu == L:
                lead += t.beta/m
            if rho == L:
                lead += t.beta**m*(-1 if l == 0 else 1)
            assert max(g) == L and g[L] == (1+rho)**2*lead != 0
            if m == 1:
                loss = (parity == 0) == (v == 2)
            elif m >= 3:
                loss = v in (1, 3)
            elif v in (1, 3):
                loss = rho <= Q(1, 3) or parity == 1
            else:
                loss = parity == 1 and (rho > Q(1, 3) or rho == Q(1, 3) and v == 4)
            assert loss == (lead > 0)
            count += 1
    return count


def check_slope(seq, k):
    a = multiply(seq, k+1)
    b = sum(t.shift for t in seq)
    d = sum(t.s*t.a*t.d for t in seq)
    c = sum(t.s*t.a**2*t.c for t in seq)
    l = k + b
    u, v, w = a[k-1:k+2]
    slope = -(l+1)*u[0]*w[0]/v[0]**2*(u[1]/u[0]+w[1]/w[0]-2*v[1]/v[0])
    assert abs(slope/(2*c*k/d**2)-1) < Q(1, 10)


def run():
    cancel = (Type(2, 1, Q(1, 3), a=Q(3)), Type(3, 1, Q(1, 5), a=Q(4)))
    e, _, _ = exponentials(cancel)
    assert e == {Q(1): Q(1), Q(-5, 19): Q(-1, 25)}
    count = check_tuple(cancel)
    sample = [Type(v, p, rho, s=v, a=Q(p+1, v+1))
              for v, (p, rho) in product(range(1, 5),
                                        ((1, Q(3, 8)), (2, Q(1, 8)), (3, Q(1, 12))))]
    for i, x in enumerate(sample):
        count += check_tuple((x,))
        for y in sample[i:]:
            count += check_tuple((x, y))
    for i in range(0, len(sample), 2):
        count += check_tuple(tuple(sample[i:]+sample[:i])[:4])
    for seq in (cancel, sample[::3], sample[2::3], sample[5:8], [sample[0]]*5):
        check_slope(seq, 80)
    print(f"{count:,} exact leading coefficients, {check_phase()} parity cases, "
          "one exact cancellation and five finite slope comparisons.")


if __name__ == "__main__":
    run()
