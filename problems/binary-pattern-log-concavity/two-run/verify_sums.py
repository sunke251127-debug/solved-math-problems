"""Independent sums of two-run scores. Exact checks of the analytic inequalities.

This script uses the outward-rounded integer arithmetic from triple/rigorous.py.
It also evaluates the two eventual rational candidates for Fibonacci words.
"""

from fractions import Fraction as Q
from math import comb, factorial

from triple.rigorous import Interval, ONE, S


def exp_pos(x):
    """Enclose exp(x) for 0 <= x <= 4 by summing the positive series."""
    assert 0 <= x.a and x.b <= 4*S
    term = value = ONE
    for j in range(1, 41):
        term = term*x/j
        value += term
    # Every subsequent ratio is at most 4/41.
    return value + Interval(0, (term*4/37).b)


def enclose(x, digits):
    scale = 10**digits
    i = x.a * scale // S
    assert x.b*scale < (i+1)*S
    return f"{i//scale}.{i%scale:0{digits}d}" if i >= 0 else "-" + enclose(-x, digits)


def fib_point(x):
    """D and D' from the original Fibonacci series and its derivative."""
    w = wp = ONE*0
    a, b = 2*ONE, 3*ONE
    for j in range(36):
        w += a
        wp += b
        a, b = b*x/(j+1), (a+b)*x/(j+1)
    assert 0 <= x.a <= x.b <= S
    # Sum the tail with F_(j+4) <= 3*2^j before fixed-point rounding.
    tail = Q(4*2**36, factorial(36))
    err = Interval(0, -(-S*tail.numerator // tail.denominator))
    w, wp = w+err, wp+err
    e = exp_pos(x)
    return w*wp/e, (wp**2+w**2)/e, x*wp/w


def fib_constants():
    # Exact rational bracket. Bisection would also work.
    left = ONE*4526702894397505/10**16
    right = ONE*4526702894397508/10**16
    for x, sign in [(left, 1), (right, -1)]:
        d, dp, _ = fib_point(x)
        assert ((d-x*dp)*sign).a > 0
    x = Interval(left.a, right.b)
    d, _, mu = fib_point(x)
    r = 1+x/d
    h2 = -x**3 * (5*d-1)/d**2
    gamma = 1/r
    b = -(1-gamma)**2/2+h2/(2*r**3)
    a = -h2*mu**2/(2*r**4)
    eta = (r-5*d/(5*d-1))/(2*mu)
    assert a.a > 0 and (a/4+b).b < 0
    for name, v in zip(("y", "mu", "gamma", "b", "A", "1/mu", "eta"),
                       (x, mu, gamma, b, a, 1/mu, eta)):
        print(f"{name} = {enclose(v, 11)}...")
    return mu, eta, gamma, b


def poly(a, j, n):
    """Contributions j^n P_j(n) to n! [u^n] B for n>=1."""
    h = n*(n-1)
    g = h*(n-2)
    if j == 1:
        return (1-a)*g+(2-a)*h+3*n+4*a-3
    if j == 2:
        return (2*a-1)*h/4-3*n+3-6*a
    assert j == 3
    return a*g/27-(a+1)*h/9+n+4*a-1


def tail_poly(a, j, n):
    return Q(n*(n-1), 4) if j == 2 else poly(a, j, n)


def sign_change():
    for a in [Q(7, 10), Q(1)]:
        for n in range(16):
            c = sum(j**n*poly(a, j, n) for j in (1, 2, 3))-a*4**n
            if not n:
                c += 1-a
            if n <= 5:
                assert c == 0
            elif n <= 13:
                assert c > 0
            elif n == 15:
                assert c < 0
        assert sum(j**16*tail_poly(a, j, 16) for j in (1, 2, 3)) < a*4**16
        for j in (1, 2, 3):
            # Cubic or lower. Nonnegative Newton coefficients on n>=16.
            d = [4*tail_poly(a, j, n)-j*tail_poly(a, j, n+1) for n in range(16, 20)]
            while d:
                assert d[0] >= 0
                d = [y-x for x, y in zip(d, d[1:])]


def derivative(a, x):
    e = exp_pos(x)
    d = e-1
    p = d**2-x**2*e
    q = (a*x-1)*d**2+x*d
    dp = 2*d*e-(2*x+x**2)*e
    dq = a*d**2+2*(a*x-1)*d*e+d+x*e
    return dp*q-p*dq


def bracket(a):
    lo, hi = ONE*26/10, ONE*33/10
    assert derivative(a, lo).a > 0 and derivative(a, hi).b < 0
    for _ in range(17):
        mid = (lo+hi)/2
        f = derivative(a, mid)
        if f.a > 0:
            lo = mid
        elif f.b < 0:
            hi = mid
        else:
            break
    return lo.a, hi.b


def iv_condition(steps=128):
    """The derivative numerator is affine in a for every fixed x."""
    sign_change()
    points = [ONE*(7*steps+3*i)/(10*steps) for i in range(steps+1)]
    roots = [bracket(a) for a in points]
    for i in range(steps):
        a = Interval(points[i].a, points[i+1].b)
        x = Interval(min(roots[i][0], roots[i+1][0]), max(roots[i][1], roots[i+1][1]))
        e = exp_pos(x)
        d = e-1
        mu = a*x+x/d-1
        f = x**2*e/d**2
        r = 1+(1-f)/mu
        lpp = -f*((2/x-(e+1)/d)**2-2/x**2+2*e/d**2)
        mpp = e/d**2*(x*(e+1)/d-2)
        h2 = x**2*(lpp-(r-1)*mpp)/mu
        assert mu.a > 0 and r.a > S and h2.b < 0
        assert (4*r**2*(r-1)**2+h2*(mu**2-4*r)).a > 0, (i, steps)
    print(f"Model IV: one sign change and {steps} rational parameter intervals.")


def multiply(p, q):
    """Z[phi] with phi^2=phi+1."""
    x, y = p
    z, w = q
    v = y*w
    return (x*z+v, x*w+y*z+v)


def power(p, n):
    v = (1, 0)
    while n:
        if n & 1:
            v = multiply(v, p)
        p = multiply(p, p)
        n >>= 1
    return v


def fib_gap(m, k):
    """Exact rational limiting gap of m equal-length words at score k."""
    assert m >= 1 and k >= 1
    # The three numbers are (sqrt(5))^m times W^m derivatives at zero.
    values = [[0, 0] for _ in range(3)]
    phi6 = power((0, 1), 6)
    z = power((-1, 1), 3*m)
    choose = 1
    for j in range(m+1):
        u = (m-j, 2*j-m)
        v = multiply(z, power(u, k-1))
        for pair in values:
            pair[0] += v[0]*choose
            pair[1] += v[1]*choose
            v = multiply(v, u)
        z = multiply(z, phi6)
        choose = choose*(m-j)//(j+1)
    if m % 2:
        assert all(2*p+q == 0 for p, q in values)
    else:
        assert all(q == 0 for p, q in values)
    a, b, c = (v[0] for v in values)
    return 1+k*(1-Q(a*c, b*b))


def candidates(k, mu, eta):
    y = k/mu+eta
    lo = max(1, y.a//S)
    hi = max(1, -(-y.b//S))
    # Include both sides of any integer touched by rounding.
    return [(m, fib_gap(m, k)) for m in range(lo, hi+1)]


def direct_tests(mu, eta):
    # Independent binomial convolution of the derivatives, no quadratic ring.
    w = [2, 3]
    for i in range(20):
        w.append(sum(w[-2:]))
    v = [1]+[0]*(len(w)-1)
    for m in range(1, 28):
        v = [sum(comb(i, j)*w[j]*v[i-j] for j in range(i+1)) for i in range(len(w))]
        for k in range(1, 21):
            assert fib_gap(m, k) == 1+k*(1-Q(v[k-1]*v[k+1], v[k]**2))
    assert fib_gap(3, 4) == Q(99564, 101761)
    # Check a finite window of m. No effective asymptotic threshold is assumed.
    for k in (10, 20, 30, 50, 100, 200):
        choices = candidates(k, mu, eta)
        m, g = min(choices, key=lambda item: item[1])
        assert all(g < fib_gap(i, k) for i in range(m-4, m+5) if i != m)
        print(f"K={k}: m={m}, leading gap {float(g):.12f} in the tested window.")


if __name__ == "__main__":
    import argparse
    import sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, help="Compare the asymptotic candidates at K.")
    args = parser.parse_args()
    mu, eta, gamma, b = fib_constants()
    if args.cutoff is None:
        iv_condition()
        direct_tests(mu, eta)
    else:
        if args.cutoff < 1:
            parser.error("The cutoff must be positive.")
        print("The two-candidate theorem is eventual with no explicit starting K.")
        print("Exact values below are for the stated powers at the requested column.")
        for m, g in candidates(args.cutoff, mu, eta):
            print(f"m={m}, gap near {float(g):.15f}")
            limit = getattr(sys, "get_int_max_str_digits", lambda: 0)()
            if not limit or max(g.numerator.bit_length(), g.denominator.bit_length()) < 3*limit:
                print(g)
