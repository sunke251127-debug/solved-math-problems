"""Exact, independent spot checks of the prior-work comparisons. No third-party packages."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial as fact, prod


def symbol(delta, m, n):
    """Check at most one positive eigenvalue from all principal minors."""
    def d(i, j):
        return delta.get((i, j), 0)

    for i, j in product(range(m + 1), range(n + 1)):
        if i + j < 2:
            continue
        a, b, c = d(i, j), d(i-1, j), d(i, j-1)
        e, f, g = d(i-2, j), d(i-1, j-1), d(i, j-2)
        assert min(a, b, c, e, f, g) >= 0
        assert a*e <= b*b and a*g <= c*c and e*g <= f*f
        assert a*e*g + 2*b*c*f >= a*f*f + e*c*c + g*b*b


def row(ratios):
    out = [Q(1), Q(1)]
    for r in ratios:
        out.append(r * out[-1]**2 / out[-2])
    return out


def real_shifts():
    k = 6
    for profile in (lambda x: 0, lambda x: 1, lambda x: Q(3, 7),
                    lambda x: 1/x, lambda x: min(1, 5/x), lambda x: int(x < 5)):
        def phi(s):
            return row(1/(1-profile(i+s)/(i+s)) for i in range(2, 2*k+1))

        for s, t in product(map(Q, [0, 1, "3/7", "11/2"]), repeat=2):
            x, y, z = phi(s), phi(t), phi(s+t)
            delta = {(i, j): z[i+j]/(x[i]*y[j])
                     for i, j in product(range(k+1), repeat=2)}
            symbol(delta, k, k)


def pascal():
    def choose(n, i):
        return comb(n, i) if 0 <= i <= n else 0

    m, l = 5, 4
    for s, t, u, v in product((0, 1, 3), repeat=4):
        total = m+l+u+v
        for n in range(1, m+l):
            for q in (n-1, n, n+1):
                for i in range(max(0, q-l), min(m, q)+1):
                    j = q-i
                    lower = sum(comb(q, k)*choose(s+t, s+i-k) for k in range(q+1))
                    upper = sum(comb(n+1-q, k)*choose(total-n-1, m+u-i-k)
                                for k in range(n+2-q))
                    assert lower*fact(s+i)*fact(t+j) == fact(s+t+q)
                    assert upper*fact(m+u-i)*fact(l+v-j) == fact(total-q)


def johnson():
    def masses(increments):
        out, r = [Q(1)], 0
        for value in increments:
            r += value
            out.append(out[-1]/r)
        return out

    def ratio(a, i):
        return a[i-1]/a[i] if i else 0

    for c, d in product((Q(1, 3), Q(2), Q(5, 2)), repeat=2):
        for p, q in product((0, 1, 3), repeat=2):
            a = masses(c + p*(i % 4) for i in range(12))
            b = masses(d + q*((i+1) % 5) for i in range(12))
            h = []
            last = [0, 0]
            for n in range(13):
                pairs = [(i, n-i, a[i]*b[n-i]) for i in range(n+1)]
                h.append(sum(w for i, j, w in pairs))
                mean = [sum(w*(ratio(a, i)/c-i) for i, j, w in pairs)/h[n],
                        sum(w*(ratio(b, j)/d-j) for i, j, w in pairs)/h[n]]
                assert all(x <= y for x, y in zip(last, mean))
                last = mean
                s = 1/c + 1/d
                assert sum(mean) == s * ratio(h, n) - n
                if n:
                    inc = ratio(h, n)-ratio(h, n-1)
                    assert s*inc >= 1
                    if p == q == 0:
                        assert s*inc == 1
                if n >= 2:
                    x = [(ratio(a, i)/c+ratio(b, j)/d, w) for i, j, w in pairs]
                    avg = sum(w*r/(r-1) for r, w in x)/h[n]
                    t = s*ratio(h, n)
                    assert t/(t-1) <= avg <= h[n-1]**2/(h[n-2]*h[n])


def jacobi():
    def rising(a, i):
        out = Q(1)
        for j in range(i):
            out *= a+j
        return out

    for a in map(Q, ["1/4", "1/2", 1, "3/2", "9/4"]):
        w = [1/(fact(i)*rising(a, i)) for i in range(12)]
        for z in (Q(1, 3), Q(5, 2), 6/(2*a+3)):
            if z == 1:
                continue
            x = (1+z)/(1-z)
            p, last = Q(1), Q(0)
            for j in range(12):
                if j:
                    k = j-1
                    beta = (Q(0) if k == 0 else 1/(2*a+1) if k == 1 else
                            k*(k+2*a-2)/((2*k+2*a-3)*(2*k+2*a-1)))
                    last, p = p, x*p - beta*last
                terms = [w[i]*w[j-i] for i in range(j+1)]
                value = sum(t*z**i for i, t in enumerate(terms))/sum(terms)
                assert value == ((1-z)/2)**j*p


def local():
    """Include shifted supports, terminal successors and non-LC remote triples."""
    checked = strict = 0
    for r, s, m, n in product(range(3), range(2), range(5), range(4)):
        if m+n < 2:
            continue
        M, N = m+r, n+s
        for l in range(r+s+2, M+N+1):
            lo = [(i, l-2-i) for i in range(r, M+1) if s <= l-2-i <= N]
            hi = [(i, l-i) for i in range(r, M+1) if s <= l-i <= N]
            for c in (Q(0), Q(1), Q(3, 2)):
                def make(start, end, other, seed):
                    gauge = [Q(0), max(c, Q(1))]
                    gauge.extend(c+Q(1+(i*seed) % 5, 2) for i in range(2, end+3))
                    loss = {i: (Q(1) if i+1 == end else Q((seed+i) % 4, 4))
                            for i in range(start, end+1)}
                    a, x = {}, {}
                    for i in range(start, end+1):
                        if i < start+2:
                            x[i], a[i] = Q(1), Q(seed + i)
                            continue
                        active = l-i in other
                        g = 1-c/gauge[i] if active else 1
                        q = g*(1-loss[i-2]) if active else Q(7, 3)
                        x[i] = g*x[i-1]**2/x[i-2]
                        a[i] = q*a[i-1]**2/a[i-2]
                    rev = {end-i: a[i]/x[i] for i in a}
                    return a, x, rev, gauge, loss

                a, x, xx, d, u = make(r, M, range(s, N+1), 2)
                b, y, yy, e, v = make(s, N, range(r, M+1), 3)
                lower = {}
                for i, j in lo:
                    if i == M:
                        p = v[j]
                    elif j == N:
                        p = u[i]
                    elif u[i]+v[j]:
                        p = u[i]*v[j]/(u[i]+v[j])
                    else:
                        p = 0
                    assert 0 <= p < 1
                    lower[i, j] = Q(1)/(1-p)
                upper = {(i, j): (d[i]+e[j])/(d[i]+e[j]-c) for i, j in hi}
                plus, minus = {}, {}
                mid = 0
                for i, j in product(a, b):
                    if l-2 <= i+j <= l:
                        plus[i, j] = x[i]*y[j]*upper.get((i, j), 1)
                        minus[M-i, N-j] = xx[M-i]*yy[N-j]*lower.get((i, j), 1)
                    if i+j == l-1:
                        mid += a[i]*b[j]
                symbol(plus, M, N)
                symbol(minus, M, N)
                left = sum(a[i]*b[j]*lower[i, j] for i, j in lo)
                right = sum(a[i]*b[j]*upper[i, j] for i, j in hi)
                assert left*right <= mid**2
                h = sum(a[i]*b[j] for i, j in lo)
                old = sum(a[i]*b[j]/lower[i, j] for i, j in lo)
                assert h*h <= old*left
                strict += h*h < old*left
                checked += 1
    assert strict > 0
    print(f"Three-row checks: {checked} pairs, {strict} strict improvements.")


def quartic():
    """Recover both leading coefficients of the three polynomials in word length."""
    def value(n, k, z):
        return sum(comb(k-i, i)*z**i*comb(n-k+i, k+1) for i in range(k//2+1))

    def leading(k, z):
        # Evaluate on n = 10, ..., 11+k and take finite differences.
        v = [value(n, k, z) for n in range(10, 12+k)]
        for _ in range(k):
            v = [y-x for x, y in zip(v, v[1:])]
        top = Q(v[1]-v[0], fact(k+1))
        second = Q(v[0], fact(k))-top*(k+1)*(10+Q(k, 2))
        return top, second

    def f(z):
        return 4*z**4-10*z**3-30*z**2-16*z-3

    for z in range(10):
        a, b = leading(2, z)
        c, d = leading(3, z)
        e, g = leading(4, z)
        assert 4*(1-a*e/c**2) == Q(4, 5)*(1-Q(4*z**3, (1+2*z)**2))
        assert -4*(b*c*e+a*c*g-2*a*d*e)/c**3 == Q(-16*f(z), 5*(1+2*z)**3)
    assert f(Q("4.413436023838113")) < 0 < f(Q("4.413436023838114"))


def parts():
    """Compare a positive-parts recursion to weak compositions by direct enumeration."""
    for weights in ([1, 3, 6, 6], [2, 2, 2, 2], [1, 2, 4, 8]):
        positive = {0: 1}
        h = {}
        for k in range(1, 6):
            positive = {n: sum(c*positive.get(n-i, 0) for i, c in enumerate(weights, 1))
                        for n in range(k, 4*k+1)}
            weak = [0]*(3*k+1)
            for parts_tuple in product(range(4), repeat=k):
                weak[sum(parts_tuple)] += prod(weights[i] for i in parts_tuple)
            for m, w in enumerate(weak):
                h[k, m] = Q(w, comb(k+m-1, k-1))
                assert h[k, m] == Q(positive[k+m], comb(k+m-1, m))
        for (k, m), middle in h.items():
            for p in range(1, min(k, 6-k)):
                for q in range(m+1):
                    left = h.get((k-p, m+q), 0)
                    right = h.get((k+p, m-q), 0)
                    assert left*right <= middle**2
                    if left*right:
                        w = weights+[0]
                        geometric = all(w[j]*w[0] == w[j-1]*w[1]
                                        for j in range(2, min(4, m+q)+1))
                        assert (left*right == middle**2) == geometric



if __name__ == "__main__":
    real_shifts()
    pascal()
    quartic()
    parts()
    johnson()
    jacobi()
    local()
    print("Prior-work comparisons passed with exact arithmetic.")
