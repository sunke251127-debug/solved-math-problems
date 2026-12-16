"""Independent counts and enclosures for the limiting minimizers of long patterns."""

from fractions import Fraction
from itertools import accumulate
from math import comb

from verify_length_shape import exprel, large_s, Interval, ONE, S


def plain(p, r, s, N):
    """Sum by the total number d of length-p shifts, as in Lean."""
    if r < 0:
        return 0
    return sum(comb(r-j, d)*comb(d, j)*(-1)**(d-j)*comb(N-p*d, s+r-2*j)
               for d in range(min(N//p, r)+1)
               for j in range(min(r-d, d)+1))


def count(ori, p, n, k):
    N = n-int(ori in ('I', 'II'))
    r, s = k+int(ori == 'I'), k+int(ori == 'IV')
    a = plain(p, r, s, N)
    return a+plain(p, r-1, s, N) if ori in ('I', 'II') else a


def columns(ori, p, n, end):
    """Alternative recurrence on columns using two prefix sums."""
    old = [1]+[0]*n
    if ori == 'I':
        cur = [min(i, p+1) for i in range(n+1)]
    elif ori == 'II':
        cur = [0]+[1]*n
    elif ori == 'III':
        cur = [1]*(n+1)
    else:
        cur = list(range(n+1))
    for k in range(end+1):
        yield cur[n]
        u = list(accumulate(accumulate(cur)))
        v = list(accumulate(accumulate(old)))
        nxt = [0, 0]+u[:-2]
        for i in range(p+2, n+1):
            nxt[i] -= u[i-p-2]
            if k or ori == 'I':
                nxt[i] += v[i-p-2]
        if k == 0 and ori == 'II':
            for i in range(2, n+1):
                nxt[i] += i-1
        old, cur = cur, nxt


def winner(ori, p, n, K, k):
    end = (n-int(ori in ('I', 'IV')))//2
    b = list(columns(ori, p, n, end+1))
    assert min(b[:-1]) > 0 == b[-1]
    for i, v in enumerate(b):
        if n <= 500 or i == k:
            assert count(ori, p, n, i) == v

    def gap(i):
        return Fraction((i+1)*(b[i]**2-b[i-1]*b[i+1]), b[i]**2)
    test = gap(k)
    assert all(test < gap(i) for i in range(K, end+1) if i != k)
    return end-K


def profile(s, p, z):
    """(beta,H) evaluated at s=-p log x."""
    t = ONE/p
    v = exprel(t*s)
    x = 1/(1+t*s*v)
    L = s*x*v
    B = 1/(s*exprel(s))
    h = 4*z*(t*s*v)**2*B*(1+B)
    q = 1/(1+h).sqrt()
    a = 1-L/2-L*B
    M = 1+L/2+q*a
    V = x+q*(x-L**2*B*(1+B))+q**3*h*a**2
    return t*L/M, M**2/V


def bisect(fn, l, r, steps):
    """Positive sign at r, negative at l. Both endpoints are integers / S."""
    assert fn(Interval(l, l)).b < 0 < fn(Interval(r, r)).a
    for _ in range(steps):
        m = (l+r)//2
        v = fn(Interval(m, m))
        if v.b < 0:
            l = m
        elif v.a > 0:
            r = m
        else:
            break
    return Interval(l, r)


def fivedec(x):
    a = (10**5*x.a)//S
    assert 10**5*x.b < (a+1)*S
    return a


def thresholds(p, z, target):
    def fn(s):
        return large_s(s, ONE/p, z)[0]
    left = bisect(fn, 19*S//8, 31*S//8, 52)
    right = bisect(lambda s: -fn(s), 31*S//8, 10*S, 52)
    H = profile(right, p, z)[1]
    switch = bisect(lambda s: profile(s, p, z)[1]-H, S, left.a, 42)
    vals = tuple(fivedec(profile(s, p, z)[0]) for s in (switch, left, right))
    assert vals == target, (p, z, vals)


def limiting_boundary():
    def fn(s):
        return s*2+3/exprel(s)-4
    r = bisect(fn, S, 2*S, 52)
    alpha = r/(2-1/exprel(r))
    assert fivedec(r) == 124467 and fivedec(alpha) == 83175


def verify():
    tests = winner('I', 50, 223, 7, 9)
    for ori, score in zip(('I', 'II', 'III', 'IV'), (12, 14, 14, 11)):
        tests += winner(ori, 85, 420, 9, score)
    print(f"Five full rows: {tests:,} strict comparisons.", flush=True)
    large = 0
    for ori, score in zip(('I', 'II', 'III', 'IV'), (501, 503, 503, 495)):
        large += winner(ori, 25, 6400, 448, score)
    print(f"Four length-27 examples: {large:,} strict comparisons.", flush=True)
    for p, z, vals in ((25, 0, (7034, 7252, 7710)),
                       (25, 1, (6674, 7064, 7922)),
                       (30, 1, (4634, 5453, 7580)),
                       (85, 1, (1191, 1757, 3911))):
        thresholds(p, z, vals)
    limiting_boundary()
    print("Four triples of limiting score ratios and the growing-length boundary enclosed.")


if __name__ == "__main__":
    verify()
