"""Compare all positive length ratios for a pair of type-IV words.

We work on the limiting power series. The test covers three possible
pairs, including the single-word limits at the two endpoints. No effective
starting score for the analytic reduction of finite words is assumed.
"""
from fractions import Fraction as Q
from math import comb, factorial

from verify_sum_budget import decimal, minimize, multiply


# (positive root, absolute value of negative root), after scaling y by d-b.
A = (11, 4)
B = (23, 7)


def weight(pair):
    d, b = pair
    return Q(d*b, (d-b)**2)


def gap_polynomials(k, left, right):
    """3^(k+1) times the normalized deficit, in a positive length variable."""
    def powdiff(pair, h):
        d, b = pair
        return d**h-(-b)**h

    def row(j):
        # Apart from a common constant, (j+2)! times the ordinary
        # coefficient of y^j in W_left((d-b) x y) W_right((d'-b') y).
        return [comb(j+2, i+1)*powdiff(left, i+1)*powdiff(right, j+1-i)
                for i in range(j+1)]

    x, y, z = [row(j) for j in (k-1, k, k+1)]
    den = multiply(y, y)
    num = [3**(k+1)*(b-a) for a, b in zip(multiply(x, z), den)]
    return num, den


def evaluate(p, x):
    v = 0
    for a in reversed(p):
        v = v*x+a
    return v


def literal_series(pair, n):
    # Independent recurrence with the original rational weight.
    a, b = Q(0), Q(1)
    for j in range(n):
        yield b/factorial(j+1)
        a, b = b, b+weight(pair)*a


def original(k, left, right, ratio):
    """Ordinary convolution without exponential sums or rescaled roots."""
    v = list(literal_series(left, k+2))
    w = list(literal_series(right, k+2))

    def term(j):
        return sum(v[i]*ratio**i*w[j-i] for i in range(j+1))

    return 3**(k+1)*(1-Q(k+3, k+2)*term(k-1)*term(k+1)/term(k)**2)


def minimum(k, left, right, digits=12):
    num, den = gap_polynomials(k, left, right)
    # x = t/(1-t). Clear (1-t)^(2k) and convert to the Bernstein basis.
    fac = [factorial(i)*factorial(2*k-i) for i in range(2*k+1)]
    lo, hi, t, _ = minimize([a*b for a, b in zip(num, fac)],
                            [a*b for a, b in zip(den, fac)], Q(1, 10**digits))
    if 0 < t < 1:
        ratio = t/(1-t)*Q(left[0]-left[1], right[0]-right[1])
        assert original(k, left, right, ratio) == hi
    else:
        ratio = None
    return lo, hi, ratio


def test_pairs():
    pairs = {"AA": (A, A), "AB": (A, B), "BB": (B, B)}
    assert (weight(A), weight(B)) == (Q(44, 49), Q(161, 256))
    for k in range(1, 15):
        for left, right in pairs.values():
            a, b = gap_polynomials(k, left, right)
            for x in (Q(1, 2), Q(1), Q(2), Q(7, 3)):
                ratio = x*Q(left[0]-left[1], right[0]-right[1])
                assert evaluate(a, x)/evaluate(b, x) == original(k, left, right, ratio)
    print("168 independent comparisons of limiting series and root formulas.")

    for k in (20, 22, 23, 24, 25, 26, 27, 28, 40, 41, 60, 61, 80, 81):
        expected = "AA" if k % 2 else ("BB" if k <= 24 else "AB")
        bounds = {name: minimum(k, *pair) for name, pair in pairs.items()}
        lo, hi, ratio = bounds[expected]
        assert all(hi < v[0] for name, v in bounds.items() if name != expected)
        assert ratio is not None
        if expected == "AB":
            # This also separates the optimum from the limiting length ratio.
            assert lo > Q(266, 100) and hi < original(k, A, B, Q(7, 8))
            assert Q(87, 100) < ratio < Q(7, 8)
        else:
            assert ratio == 1
        print(f"k={k}: {expected}, normalized minimum in "
              f"[{decimal(lo, 10, False)}, {decimal(hi, 10, True)}], "
              f"length ratio witness {ratio}")


if __name__ == "__main__":
    test_pairs()
