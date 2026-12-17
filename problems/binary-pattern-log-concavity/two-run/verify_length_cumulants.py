"""Cross-check length-shape.md with implicit differentiation over the rationals."""

from fractions import Fraction as F
from itertools import product
from math import comb

from verify_length_examples import count
from verify_length_shape import Interval, S, scaled, short_pattern


def box(a):
    # Outward dyadic rounding of one rational.
    return Interval(a.numerator*S//a.denominator, -(-a.numerator*S//a.denominator))


def contains(i, value):
    assert i.a <= value*S <= i.b


def cumulants(p, x, a):
    """Construct a rational tilt whose characteristic roots are rational.

    Lambda is the positive root of Lambda^2-U Lambda-z x^p.
    Use derivatives with respect to log(x), keeping z fixed.
    """
    U = [sum(j**i*x**j for j in range(1, p+1)) for i in range(5)]
    v = min(x**p/U[0]**2, F(1, 4))*a
    z = ((1+v)**2-1)*U[0]**2/(4*x**p)
    assert 0 <= z <= 1
    root = [U[0]*(2+v)/2]
    deriv = [0]
    for i in range(1, 5):
        right = z*p**i*x**p
        right += sum(comb(i, j)*U[j]*root[i-j] for j in range(1, i+1))
        right -= sum(comb(i, j)*root[j]*root[i-j] for j in range(1, i))
        root.append(right/(2*root[0]-U[0]))
        # Differentiate Lambda' = Lambda (log Lambda)'.
        lower = sum(comb(i-1, j)*root[j]*deriv[i-j] for j in range(1, i))
        deriv.append((root[i]-lower)/root[0])
    M, V, W, Q = [a+(1-x)**i*deriv[i] for i, a in enumerate(
        (1, x, x*(1+x), x*(1+4*x+x*x)), 1)]
    D = 2*V**2-M*W
    X = box(x)
    near = X.b*4 <= S or (S-X.a)*p < S//2
    contains(short_pattern(p, X, box(z)), D/(x*(1-x)) if near else D)
    B, L = x**p/(1-x**p), p*(1-x)
    f, j = scaled(X, box(1/L), box(B), box(B*L), box(B*L**2), box(z), box((1-x)/x))
    contains(f, (D+4*x*(1-x))/(B*L**3))
    contains(j, (M*Q-3*V*W+(1+2*x)*D)/(B*L**4))


def literal():
    comparisons = 0
    for n in range(1, 11):
        words = [''.join(bits)+'1' for bits in product('01', repeat=n-1)]
        for p in range(2, 7):
            for ori, base, extra in (('I', '10', '01'), ('II', '01', '10'),
                                     ('III', '01', '01'), ('IV', '10', '10')):
                expected = [count(ori, p, n, k) for k in range(n+1)]
                for a in range(1, p+2):
                    pat = extra[0]*a+extra[1]*(p+2-a)
                    row = [0]*(n+1)
                    for w in words:
                        k = w.count(base)+sum(w.startswith(pat, i) for i in range(n))
                        row[k] += 1
                    assert row == expected
                    comparisons += len(words)
    return comparisons


def verify():
    tests = 0
    for p in (*range(2, 32), 50, 85):
        for x in (F(1, 5), F(1, 3), F(1, 2), F(4, 5), F(6, 7), F(31, 32), F(999, 1000)):
            for a in (0, F(1, 3), 1):
                cumulants(p, x, a)
                tests += 1
    print(f"{tests} exact implicit-derivative checks and {literal():,} word-pattern pairs.")


if __name__ == "__main__":
    verify()
