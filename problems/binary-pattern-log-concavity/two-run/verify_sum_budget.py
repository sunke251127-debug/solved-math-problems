"""Exact enclosures for the Fibonacci products in the bounded-count theorem.

The asymptotic reduction has no effective starting column. This program
certifies the indicated products, without assuming that a small score is
already in the asymptotic regime. It uses the Python standard library only.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import count
from math import comb, factorial

from triple.rigorous import Interval, ONE, S
from verify_sums import exp_pos, enclose, fib_gap


def fibonacci(size):
    x, y = 2, 3
    for _ in range(size):
        yield x
        x, y = y, x+y


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def times_w(row, fib):
    """Exponential coefficients of W times the given row."""
    return [sum(comb(j, i)*fib[i]*row[j-i] for i in range(j+1))
            for j in range(len(row))]


def scored(x, y, z, k):
    return (k+1)-k*Q(x*z, y*y)


def shift_one(p):
    """Ordinary coefficients after lambda = 1+x."""
    out = list(p)
    for i in range(len(p)-2, -1, -1):
        for j in range(i, len(p)-1):
            out[j] += out[j+1]
    return out


def candidates(k, m):
    """All equal powers up to m, then the one-variable family at m."""
    if k < 1 or m < 1:
        raise ValueError("The score and budget must be positive.")
    f = list(fibonacci(k+2))
    prev = [1]+[0]*(k+1)
    equal = []
    for r in range(1, m+1):
        new = times_w(prev, f)
        equal.append(scored(*new[k-1:k+2], k))
        if r == m:
            break
        prev = new
    if m == 1:
        return equal, [equal[0].numerator], [equal[0].denominator]

    def row(j):
        p = [comb(j, i)*f[i]*prev[j-i] for i in range(j+1)]
        assert sum(p) == new[j]
        return shift_one(p)

    x, y, z = [row(j) for j in (k-1, k, k+1)]
    den = multiply(y, y)
    num = [(k+1)*b-k*a for a, b in zip(multiply(x, z), den)]
    # t=1-1/lambda. Homogenization gives x=t/(1-t). Divide by
    # binom(2k,i) to obtain Bernstein coefficients, times (2k)!.
    fac = [factorial(i)*factorial(2*k-i) for i in range(2*k+1)]
    assert Q(num[0], den[0]) == equal[-1]
    assert Q(num[-1], den[-1]) == equal[0]
    return equal, [a*b for a, b in zip(num, fac)], [a*b for a, b in zip(den, fac)]


def halves(row):
    """de Casteljau bisection. Both children have common scale 2^degree."""
    n = len(row)-1
    cur = list(row)
    left, right = [], []
    for j in range(n, -1, -1):
        left.append(cur[0] << j)
        right.append(cur[-1] << j)
        cur = [x+y for x, y in zip(cur, cur[1:])]
    return left, right[::-1]


def minimize(num, den, eps, max_steps=10000):
    """Return low <= min <= high using only exact Bernstein ratios.

    The upper bound is attained at t=sample. The lower bound covers
    the full closed interval 0 <= t <= 1.
    """
    assert eps > 0 and len(num) == len(den) and min(den) > 0
    todo, serial = [], count()
    hi = Q(num[0], den[0])
    sample = Q(0)

    def visit(a, b, left, right):
        nonlocal hi, sample
        for i, t in ((0, left), (-1, right)):
            value = Q(a[i], b[i])
            if value < hi:
                hi, sample = value, t
        # Since the denominator coefficients are positive, this is
        # a convex-combination bound for the whole parameter interval.
        u, v = hi.numerator, hi.denominator
        for x, y in zip(a, b):
            if x*v < y*u:
                u, v = x, y
        if u*hi.denominator < v*hi.numerator:
            heappush(todo, (Q(u, v), next(serial), left, right, a, b))

    visit(num, den, Q(0), Q(1))
    steps = 0
    while todo and todo[0][0] < hi-eps:
        if steps >= max_steps:
            raise ArithmeticError("Subdivision budget exhausted")
        _, _, left, right, a, b = heappop(todo)
        mid = (left+right)/2
        al, ar = halves(a)
        bl, br = halves(b)
        visit(al, bl, left, mid)
        visit(ar, br, mid, right)
        steps += 1
    low = min(todo[0][0], hi) if todo else hi
    assert 0 <= hi-low <= eps
    return low, hi, sample, steps


def describe(k, m, digits=12):
    equal, num, den = candidates(k, m)
    low, high, sample, steps = minimize(num, den, Q(1, 10**digits))
    best = min(equal)
    if high < best:
        mode = 'unequal'
    elif low >= best:
        mode = f'equal-{equal.index(best)+1}'
    else:
        mode = 'unresolved'
    low, high = min(best, low), min(best, high)
    return mode, low, high, sample, steps



def direct(k, m, scale):
    """Independent evaluation at a rational length ratio, with no shift."""
    if m == 1:
        return fib_gap(1, k)
    fib = list(fibonacci(k+2))
    row = [1]+[0]*(k+1)
    for _ in range(m-1):
        row = times_w(row, fib)
    slope = [x*scale**i for i, x in enumerate(fib)]
    return scored(*times_w(row, slope)[k-1:k+2], k)


def check_transform():
    for k in range(1, 13):
        for m in range(1, 7):
            eq, num, den = candidates(k, m)
            assert eq == [fib_gap(i, k) for i in range(1, m+1)]
            n = len(num)-1
            for a, b in ((0, 1), (1, 4), (2, 3), (7, 8)):
                weights = [comb(n, j)*a**j*(b-a)**(n-j) for j in range(n+1)]
                val = Q(sum(w*x for w, x in zip(weights, num)),
                        sum(w*y for w, y in zip(weights, den)))
                assert val == direct(k, m, Q(b, b-a))
    print("Checked the Bernstein transform at 288 rational parameters.")


def root(fun, left, right):
    """Verify the signs at exact dyadic endpoints before bisection."""
    assert fun(left).b < 0 < fun(right).a
    for _ in range(58):
        mid = (left+right)/2
        sign = fun(mid)
        if sign.b < 0:
            left = mid
        elif sign.a > 0:
            right = mid
        else:
            break
    return Interval(left.a, right.b)


def constants():
    phi = (1+(5*ONE).sqrt())/2
    theta = phi/(5*ONE).sqrt()
    eta = phi**(-6)

    def prob(x):
        return eta/(exp_pos(x)+eta)

    def slope(x):
        p = prob(x)
        return x*(1-2*p+p*(1-p)/(theta-p))-1

    xa = root(slope, ONE, 2*ONE)
    xb = root(lambda x: x*(1-2*prob(x))-2, 2*ONE, 3*ONE)
    a, b = [x*(theta-prob(x)) for x in (xa, xb)]
    e = xb**2/4-1
    vb = b+e
    tau = vb/(1+e).sqrt()
    c0 = -1+vb/(3*(1+e))
    assert 0 < a.a and a.b < b.a and e.a > 0
    for name, v in (("x_a", xa), ("a", a), ("1/a", 1/a),
                    ("x_b", xb), ("b", b), ("1/b", 1/b), ("e", e),
                    ("b/(b+e)", b/vb), ("tau", tau), ("C0", c0),
                    ("lambda/k limit", 1/(theta*xb)), ("cubic M=2", -e*(1+e)/3)):
        print(f"{name} = {enclose(v, 12)}...")
    return e


def decimal(q, places, up):
    if q < 0:
        return "-" + decimal(-q, places, not up)
    scale = 10**places
    z = -((-q*scale)//1) if up else (q*scale)//1
    return f"{z//scale}.{z%scale:0{places}d}"


def report(k, m, digits):
    mode, lo, hi, sample, steps = describe(k, m, digits)
    print(f"k={k}  M={m}  {mode}  [{decimal(lo, digits, False)}, "
          f"{decimal(hi, digits, True)}]  {steps} splits")
    if mode == "unequal":
        assert 0 < sample < 1
        scale = 1/(1-sample)
        assert direct(k, m, scale) == hi
        print(f"  Rational witness for the upper endpoint before rounding: {scale}")
    return mode, lo, hi


def tests():
    for q in (Q(-13, 17), Q(-7, 5), Q(0), Q(8, 9), Q(7, 5)):
        assert Q(decimal(q, 5, False)) <= q <= Q(decimal(q, 5, True))
    check_transform()
    e = constants()
    assert describe(3, 2)[0] == "equal-1"
    for m, k in ((6, 11), (12, 21), (24, 41), (40, 66), (64, 104)):
        assert report(k, m, 12)[0] == f"equal-{m}"
        assert report(k+1, m, 12)[0] == "unequal"
    for k in (40, 80, 160):
        mode, lo, hi = report(k, 2, 16)
        assert mode == "unequal"
        residual = Interval(lo.numerator*S//lo.denominator,
                            -(-hi.numerator*S//hi.denominator))
        delta = (residual-1+e/k)*k**3+e*(1+e)/3
        assert (delta.absolute()*k**2*100).b < S
    print("Checked 10 comparisons across the switch and 3 cubic residuals.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--score", type=int)
    parser.add_argument("--budget", type=int)
    parser.add_argument("--digits", type=int, default=12)
    args = parser.parse_args()
    print("Candidate products only. No effective threshold for the theorem.")
    if args.score is None and args.budget is None:
        tests()
    elif min(args.score or 0, args.budget or 0, args.digits) <= 0:
        parser.error("supply positive --score, --budget and --digits")
    else:
        report(args.score, args.budget, args.digits)
