"""Independent, exact tests of sums-critical.md and sums-even.md.

All polynomial checks use integers. For z=a/b, column k is multiplied
by b**k. The cross-products acquire the same factor b**(2*k).
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb


def reference(p, z, n):
    """Derivatives at zero of W and W^2, each scaled by b**k."""
    a, b = z.numerator, z.denominator
    u = [1, (p+1)*b]
    for _ in range(n-1):
        u.append(b*(p*u[-1]+a*u[-2]))
    return u, [sum(comb(k, i)*u[i]*u[k-i] for i in range(k+1))
               for k in range(n+1)]


def det(x, k):
    return x[k-1]*x[k+1]-x[k]**2


def limit_checks():
    checks = 0
    for p, z in product((1, 2, 3, 8, 101),
                        (1, Q(99, 100), Q(9, 10), Q(4, 5), Q(19, 25),
                         Q(3, 4), Q(2, 3), Q(1, 2), Q(1, 1000))):
        a, b = z.numerator, z.denominator
        D = b*p*p+4*a
        H = b*(p+1)-a
        # Initial values of b**(j+1) S_j, computed from symmetric polynomials.
        s = [b*(p*p+2*p+2)+2*a, b*b*(p**3+2*p*p+p)+b*a*(3*p+4)]
        for _ in range(100):
            s.append(b*(p*s[-1]+a*s[-2]))
        u, v = reference(p, z, 101)
        first = None
        for k in range(1, 101):
            assert D*v[k] == 2**k*s[k]-2*H*(p*b)**k
            assert D*det(v, k) == 2**k*H*b**k*(
                2*H*(-2*a)**(k-1) - p**(k-1)*s[k-1])
            if k % 2 == 0:
                assert det(u, k) > 0 and det(v, k) < 0
            else:
                assert det(u, k) < 0
                if 4*z <= 3*p*p:
                    assert det(v, k) < 0
                if det(v, k) > 0 and first is None:
                    first = k
                if first is not None:
                    assert det(v, k) > 0
            checks += 1
        if 4*z > 3*p*p:
            assert first == {1: 7, Q(99, 100): 7, Q(9, 10): 11,
                             Q(4, 5): 23, Q(19, 25): 95}[z]
        else:
            assert first is None
        if p == z == 1:
            assert 1 - 7*Q(det(v, 7), v[7]**2) == Q(6486985, 6487209)
    print(f"{checks:,} exact binomial-square determinants and parity checks.")


@lru_cache(None)
def terms(k, z):
    """Tiling formula (5), after collecting terms with the same shift."""
    a, b = z.numerator, z.denominator
    out = {}
    for r in (k, k-1):
        for v in range(r//2+1):
            i = 1+r-v
            out[i] = out.get(i, 0)+a**v*b**(k-v)*comb(r-v, v)
    return tuple(out.items())


def row(n, m, z):
    return [sum(c*comb(n-i, k) for i, c in terms(k, z) if i <= n)
            for k in range(m+1)]


def literal():
    # For each orientation, count actual overlapping hits. Weighting a word
    # with i basic and j extra hits by b**i a**j gives the scaled column.
    total = 0
    for z, extra in product((1, Q(3, 4), Q(4, 5), Q(19, 25)), ("100", "110")):
        a, b = z.numerator, z.denominator
        for n in range(1, 13):
            r = [0]*(n+1)
            for bits in product("01", repeat=n-1):
                w = "".join(bits)+"1"
                i = sum(w.startswith("01", t) for t in range(n))
                j = sum(w.startswith(extra, t) for t in range(n))
                r[i+j] += b**i*a**j
                total += 1
            assert r == row(n, n, z)
    print(f"{total:,} independently counted weighted words.")


def sign(n, k, z):
    a = row(n, k+1, z)
    u, v, w = (sum(a[i]*a[j-i] for i in range(j+1)) for j in range(k-1, k+2))
    return k*v*v-(k+1)*u*w


def differences(k, z):
    a = [sign(k+2+i, k, z) for i in range(2*k+2)]
    while a:
        yield a[0]
        a = [y-x for x, y in zip(a, a[1:])]


def certify(k, z, switch):
    first = (3*((k+1)//2)+2)//2
    assert all(sign(n, k, z) > 0 for n in range(first, k+2))
    a = list(differences(k, z))
    assert all(x > 0 for x in a[:-2]) and a[-1] == 0
    if switch is None:
        assert a[-2] > 0
    else:
        assert a[-2] < 0 and switch > k+2
        assert sign(switch-1, k, z) > 0 > sign(switch, k, z)
        for n in (switch-1, switch):
            assert sign(n, k, z) == sum(d*comb(n-k-2, i) for i, d in enumerate(a[:-1]))
        print(f"z={z}, k={k}, first length below one is {switch}.")
    if k == 7 and z == 1:
        assert a[-2] == -3075072

def finite():
    for k in (1, 3, 5):
        certify(k, 1, None)
    for k, n in ((7, 246127), (9, 178726), (11, 773623), (13, 4271294),
                 (15, 25968481), (17, 165733485), (31, 104807721561731)):
        certify(k, 1, n)
    for k, z, n in ((7, Q(99, 100), 1013860), (11, Q(9, 10), 2645913),
                    (23, Q(4, 5), 3759664585428),
                    (95, Q(19, 25), 1450562177551536783896436652597405261530057795470)):
        certify(k, z, n)


if __name__ == "__main__":
    limit_checks()
    literal()
    finite()
