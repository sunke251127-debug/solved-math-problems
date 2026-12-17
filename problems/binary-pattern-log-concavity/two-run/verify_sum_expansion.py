"""Exact Fourier and generating function tests for independent sums. No packages."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def add(*terms):
    result = Counter()
    for factor, polynomial in terms:
        for powers, value in polynomial.items():
            result[powers] += factor*value
    return {key: val for key, val in result.items() if val}


def multiply(a, b):
    result = Counter()
    for left, x in a.items():
        for right, y in b.items():
            result[tuple(i+j for i, j in zip(left, right))] += x*y
    return result


def moment(degree):
    """Gaussian expectation of (iU)^degree."""
    return 0 if degree % 2 else (-1)**(degree//2)*prod(range(1, degree, 2))


def integrated(order, shift):
    """[z^order] after Gaussian integration, in normalized cumulants 3,...,8."""
    polynomial = {}
    for powers in product(*(range(order//j+1) for j in range(1, 7))):
        e = order-sum(j*powers[j-1] for j in range(1, 7))
        if e < 0:
            continue
        total = e+sum(j*powers[j-3] for j in range(3, 9))
        scale = prod(factorial(j)**powers[j-3]*factorial(powers[j-3]) for j in range(3, 9))
        v = Q((-shift)**e*moment(total), factorial(e)*scale)
        if v:
            polynomial[powers] = v
    return polynomial


def local_log(shift):
    for power in (1, 3, 5, 7):
        assert not integrated(power, shift)
    a, b, c = (integrated(num, shift) for num in (2, 4, 6))
    return (a, add((1, b), (Q(-1, 2), multiply(a, a))),
            add((1, c), (-1, multiply(a, b)), (Q(1, 3), multiply(a, multiply(a, a)))))


def bernoulli_cumulants(p):
    """Bernoulli cumulants divided by variance using p(1-p) d/dp."""
    result, poly = [], [1]
    for i in range(3, 9):
        new = [0]*(len(poly)+1)
        for j, c in enumerate(poly):
            new[j] += (j+1)*c
            new[j+1] -= (j+2)*c
        poly = new
        result.append(sum(c*p**j for j, c in enumerate(poly)))
    return result


def fourier_test():
    logs = [local_log(j) for j in (-1, 0, 1)]
    ratio = [add((1, a), (-2, b), (1, c)) for a, b, c in zip(*logs)]
    assert ratio[0] == {(0,)*6: -1}
    assert ratio[1] == {(2, 0, 0, 0, 0, 0): 1, (0, 1, 0, 0, 0, 0): Q(-1, 2)}
    # Binomial adjacent ratio is 1/((1+p/V)(1+(1-p)/V)).
    # The endpoints p=0 and 1 test Poisson and its reflection.
    for j in range(21):
        p = Q(j, 20)
        values = bernoulli_cumulants(p)
        for i, polynomial in enumerate(ratio, 1):
            observed = sum(c*prod(u**e for u, e in zip(values, powers))
                           for powers, c in polynomial.items())
            assert observed == (-1)**i * (p**i+(1-p)**i)/i
    print("Symbolic Fourier expansion through V^-3 and 21 binomial specializations.")


def literal(base, extra, n, z):
    row = Counter()
    for bits in product("01", repeat=n-1):
        word = "".join(bits)+"1"
        score = sum(word.startswith(base, i) for i in range(n))
        extra_hits = sum(word.startswith(extra, i) for i in range(n))
        row[score+extra_hits] += z**extra_hits
    return row


def test_numerators():
    checked = 0
    for p, z, typ in product((1, 2, 3, 5), (Q(1), Q(1, 2)), range(4)):
        a, b, h = (2, 3, [2, 1, 0, 2]) if p == 1 else (1, 2, [1, 0, 0, 1])
        base = ("10", "01", "01", "10")[typ]
        extra = "0"+"1"*(p+1) if typ in (0, 2) else "1"+"0"*(p+1)
        den = {(0, 0): 1, (1, 0): -2, (2, 0): 1, (2, 1): -1,
               (p+2, 1): 1, (p+2, 2): -z}
        num = [{(1, 0): 1, (p+2, 0): -1, (p+2, 1): z},
               {(1, 0): 1, (2, 0): -1, (2, 1): 1},
               {(0, 0): 1, (1, 0): -1}, {(1, 0): 1}][typ]
        # Scale x=w^a s, t=w^-b and retain the first two powers of w.
        terms = {(a*i-b*j, i): c for (i, j), c in den.items() if a*i-b*j <= 1}
        if p == 1:
            assert terms == {(0, 0): 1, (0, 3): -z, (1, 2): -1}
        else:
            expected = {(0, 0): 1, (0, 2): -1, (1, 1): -2}
            if p in (2, 3):
                expected[p-2, p+2] = -z
            assert terms == expected
        front = {(a*i-b*j, i): c for (i, j), c in num.items() if a*i-b*j <= h[typ]}
        assert front == {(h[typ], (1, 2, 0, 1)[typ]): 1}
        rows = [Counter({0: 1}) if typ == 2 else Counter()]
        for n in range(1, 13):
            row = literal(base, extra, n, z)
            assert sorted(row) == list(range((a*n-h[typ])//b+1))
            rows.append(row)
            for k in range(n+3):
                coeff = sum(c*rows[n-i][k-j] for (i, j), c in den.items() if i <= n)
                assert coeff == num.get((n, k), 0)
                checked += 1
    print(f"{checked:,} coefficients reconstructed from words, 32 high-score scalings.")


if __name__ == "__main__":
    fourier_test()
    test_numerators()
