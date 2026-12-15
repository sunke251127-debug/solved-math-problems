"""Tests independent of the inequality certificates for triple counts."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial

from edges import access, polynomials, require, BOUNDS, WITNESSES
from radical import system


def spellings(j):
    base = "10" if j in (0, 3) else "01"
    a, b = "01" if j in (0, 2) else "10"
    for i, side in product((1, 2), (0, 1)):
        yield base, a*i+b*(3-i), a*(i+side)+b*(4-i-side)


def literal(pats, n):
    counts = Counter()
    for u in product("01", repeat=n-1):
        word = "".join(u)+"1"
        k = sum(word.startswith(p, i) for p in pats for i in range(n))
        counts[k] += 1
    return counts


def direct(pats, nmax):
    # Track actual suffixes at the right endpoint while appending bits.
    frontier = Counter({("", 0): 1})
    for _ in range(nmax):
        new = Counter()
        counts = Counter()
        for (suffix, k), a in frontier.items():
            for bit in "01":
                w = suffix+bit
                score = k+sum(w.endswith(p) for p in pats)
                new[w[-3:], score] += a
                if bit == "1":
                    counts[score] += a
        yield counts
        frontier = new


def test_counts():
    nmax = 90
    rows = polynomials(nmax)
    for j in range(4):
        cf = access(rows, j)
        for pats in spellings(j):
            for n, dist in enumerate(direct(pats, nmax), 1):
                if n <= 11:
                    require(literal(pats, n) == dist, pats, n, "literal")
                top = (3*n-(3, 2, 0, 3)[j])//4
                require(set(dist) == set(range(top+1)), pats, n, top)
                for k in range(top+1):
                    require(dist[k] == cf(n-k-int(j != 2), k), pats, n, k, "entry")
                    if k:
                        g = (k+1+int(j == 3))*(1-Fraction(dist[k-1]*dist[k+1],
                                                           dist[k]**2))
                        require(g >= Fraction(*BOUNDS[j]), pats, n, k, g)
                        require((g == Fraction(*BOUNDS[j])) == ((n, k) == WITNESSES[j]),
                                pats, n, k, "equality")
                        if j == 3:
                            base = g*Fraction(k+1, k+2)
                            require(base >= Fraction(69, 143), pats, n, k, base)
    print("16 triples: exhaustive through n=11 and independent suffix counts through n=90.")


def pair_at(f, y, w):
    return (sum(a*y**j for j, a in f.a.items())
            + w*sum(b*y**j for j, b in f.b.items()))


def test_differentiation(q=3):
    _, _, _, nums, ampl, _ = system(q)
    # Compare Taylor coefficients modulo the fifth power of the variable.
    # W is chosen by enumeration. No numerical derivative or CAS is needed.
    prime, length = 1009, 5

    def add(*xs):
        return [sum(v) % prime for v in zip(*xs, strict=True)]

    def times(a, b):
        return [sum(a[i]*b[n-i] for i in range(n+1)) % prime for n in range(length)]

    def scale(a, q):
        return [v*q % prime for v in a]

    def divide(a, b):
        out = []
        for n in range(length):
            residual = a[n]-sum(out[i]*b[n-i] for i in range(n))
            out.append(residual*pow(b[0], -1, prime) % prime)
        return out

    def root(a, r):
        out = [r]
        for n in range(1, length):
            residual = a[n]-sum(out[i]*out[n-i] for i in range(1, n))
            out.append(residual*pow(2*r, -1, prime) % prime)
        return out

    count = 0
    one = [1]+[0]*(length-1)
    roots = {i*i % prime: i for i in range(1, prime)}
    for y in range(1, prime):
        a = (sum(y**i for i in range(q))**2+4*y**(q-2)) % prime
        if a not in roots:
            continue
        for w in (roots[a], -roots[a]):
            Y = [y*pow(factorial(k), -1, prime) % prime for k in range(length)]
            powers = [one]
            for _ in range(1, q):
                powers.append(times(Y, powers[-1]))
            Q = add(*powers)
            W = root(add(times(Q, Q), scale(powers[-2], 4)), w)
            lam = add(one, scale(times(Y, add(Q, W)), pow(2, -1, prime)))
            if not lam[0]:
                continue
            der = [j*lam[j] % prime for j in range(1, length)]+[0]
            logarithm = divide(der, lam)
            ell = 2*lam[0]
            for j in range(1, length):
                d = 2**j*w**(2*j-1)*ell**j
                require((pair_at(nums[j], y, w)-logarithm[j-1]*factorial(j-1)*d)
                        % prime == 0, j, y, w)
            delta = times(Y, W)
            p = divide(add(lam, scale(one, -1)), delta)
            t = divide(lam, delta)
            first = add(times(add(*powers[:-1]), p), times(powers[-1], t))
            amps = [add(p, divide(first, lam)),
                    add(p, times(Y, t)), p, t]
            for (F, b, e), A in zip(ampl, amps, strict=True):
                for j in range(3):
                    d = 2**(j+1)*w**(2*j+1)*ell**(b+j)*y**e
                    require((pair_at(F[j], y, w)-A[j]*factorial(j)*d) % prime == 0,
                            j, y, w, b, e)
            count += 1
    require(count > (900 if q == 3 else 600), q, count)
    print(f"Taylor checks over F_{prime}, q={q}: {count:,} points on both branches.")


def test_large():
    from large import candidates, large_column, last_coefficients
    from columns import fixed, tilings

    small = polynomials(100)
    for m in (0, 1, 4, 50, 80, 100):
        for k in (9, 17, 33, 60, 300, 317):
            got = list(last_coefficients(m, k))
            want = [(small[m]+[0]*320)[i] for i in range(k-9, k+1)]
            require(got == want, m, k)

    # A second implementation, using the sign variations and (1),
    # checks the critical column on both sides of the analytic split.
    table = polynomials(850)
    data = tilings(359)
    for j, k in enumerate((257, 300, 324, 340)):
        require(large_column(j, k) == fixed(data, table, j, k), j, k)
    # Some enclosures straddle a single integer. Compare this branch
    # of the algorithm with a global certificate independent of bisection.
    for j, k, m in ((1, 350, 18909), (2, 358, 19353), (3, 339, 18357)):
        require(candidates(j, k) == [m], j, k)
        require(large_column(j, k) == fixed(data, table, j, k), j, k)
    print("Two-length algorithm agrees with independent column certificates.")


def test_limit():
    from refined import get_jets, proxy_coefficients
    from rigorous import S, Interval, ONE
    left, right = 14*ONE/1000, 21*ONE/1000
    require(69*(left*get_jets(left, 3)[0][1]).a > S)
    require(44*(right*get_jets(right, 3)[0][1]).b < S)
    a, b = 1755954466687, 1755954466688
    den = 10**14
    p, q = a*S//den, -(-b*S//den)
    h, vals = proxy_coefficients(Interval(p, q))
    g = vals[0][0]
    g_left = proxy_coefficients(Interval(p, p))[1][0][0]
    g_right = proxy_coefficients(Interval(q, q))[1][0][0]
    require(g_left.der.b < 0 < g_right.der.a, g_left.der, g_right.der)
    rate = 1+1/h
    require(rate.a*10**6 > 55220276*S and rate.b*10**6 < 55220277*S, rate)
    require(g.val.a*10**9 > 991819019*S and g.val.b*10**9 < 991819020*S, g.val)
    print("Asymptotic minimum in (0.991819019, 0.991819020), n/k in (55.220276, 55.220277) in the limit.")


if __name__ == "__main__":
    test_counts()
    test_differentiation()
    test_large()
    test_limit()
