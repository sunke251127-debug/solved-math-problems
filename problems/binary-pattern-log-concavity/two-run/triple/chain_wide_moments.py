"""Scaled geometric sums, moments and cumulants for chains-uniform.md.

The compact chart includes the endpoint p=0. All values, including
exponential bounds and Taylor remainders, use integer arithmetic.
"""

from functools import lru_cache
from math import factorial

from edges import require
from rigorous import Interval, ONE, S, ZERO


def join(lo, hi):
    return Interval(lo.a, hi.b)


def positive(x):
    require(x.a > 0, "need strict positivity", x)
    return x


def cap(x):
    return Interval(max(x.a, 0), min(x.b, S))


def intersection(x, y):
    return Interval(max(x.a, y.a), min(x.b, y.b))


@lru_cache(maxsize=32768)
def exponential(i):
    """exp(-x) and (1-exp(-x))/x at x=i/S in [0,32]."""
    require(0 <= i <= 32*S, "exp", i)
    z = Interval(i, i)/256
    # Positive series (exp(z)-1)/z through its z^11 term and at most
    # twice its z^12 term. The remaining ratios are at most 1/112.
    u = Interval(S, 2*S)
    for j in range(12, 0, -1):
        u = 1+u*z/(j+1)
    e = 1/(1+z*u)
    u *= e
    for _ in range(8):
        u = u*(1+e)/2
        e = e**2
    return cap(e), cap(u)


def exp_pair(x):
    lo, hi = exponential(x.b), exponential(x.a)
    return join(lo[0], hi[0]), join(lo[1], hi[1])


def positive_series(x, first, step):
    """sum x^(step*j)/(first+step*j)! for 0 <= x <= 4."""
    u = Interval(S, 2*S)
    for j in range(32, 0, -1):
        i = first+step*j
        u = 1+(u*x/i if step == 1 else u*x**2/(i*(i-1)))
    return u/factorial(first)


def numerator(j):
    i = 2*j
    return 6*(4**j-4)-i*(i-1)*(i-2)*(i-3)


def fourth(x):
    # The scaled numerator has a negative constant and a positive tail.
    u = Interval(S, 2*S)
    for j in range(24, 5, -1):
        u = 1+u*x**2*numerator(j)/(2*j*(2*j-1)*numerator(j-1))
    return 2*numerator(5)*x**2*u/factorial(10)-ONE/120


@lru_cache(maxsize=32768)
def small_endpoint(i):
    require(0 <= i <= 4*S, "small argument", i)
    x = Interval(i, i)
    mean = positive_series(x, 2, 1)/positive_series(x, 1, 1)
    a = 2*positive_series(x, 2, 2)
    b = 2*positive_series(x, 4, 2)
    return mean, a, b, fourth(x)


def cumulants(x):
    """First, second, fourth cumulants of density proportional to exp(-x u)."""
    lo, hi = small_endpoint(x.a), small_endpoint(x.b)
    # The mean decreases. Each remaining series is increasing.
    a, b, c = [join(lo[i], hi[i]) for i in range(1, 4)]
    return join(hi[0], lo[0]), b/a, c/a**2


def fourth_geom(t):
    return t*(1+4*t+t**2)


def geometric(t, tq, tr, W, far):
    """zeta=1-t. W=(q+1)*zeta on the compact chart with omega>4."""
    z = cap(1-t)

    def dist(w, size):
        u = size/(1-w)
        h = t-w*u
        v = t-w*u**2
        return h, v, fourth_geom(t)-fourth_geom(w)*u**4+3*v**2

    return (z, t, tq, tr, ONE, 1-tr, 1-tq, *dist(tr, W),
            *dist(tq, W if far else W-z), W)


def compact(p, omega):
    """p=1/(q+1), t=exp(-p*omega), 0<=omega<=32."""
    tau = p*omega
    t, u = exp_pair(tau)
    tq, gq = exp_pair((1-p)*omega)
    tr, gb = exp_pair(omega)
    if omega.b > 4*S:
        return geometric(t, tq, tr, omega*u, False)

    # Near zero use zeta=p. The resulting chart includes omega=p=0.
    B = gb/u
    Q = (1-p)*gq/u
    mean, var, cumul = cumulants(tau)

    def dist(a, x):
        h0, v0, c0 = cumulants(x)
        h = a*h0-p*mean
        v = a**2*v0-p**2*var
        return h, v, a**4*c0-p**4*cumul+3*v**2

    return (p, t, tq, tr, omega*u, B, Q,
            *dist(ONE, omega), *dist(1-p, (1-p)*omega), ONE)


# When omega>=32 and q>=9, W=(q+1)(1-t) lies in [9,omega].
# For 0<=j<=4, t^(q-2) W^j <= exp(-0.7*32) * 32^j.
FAR = join(ZERO, exp_pair(112*ONE/5)[0])


def distant(t):
    """32 is used only in terms carrying an exponential factor."""
    return geometric(t, FAR*t**2, FAR*t**3, 32*ONE, True)
