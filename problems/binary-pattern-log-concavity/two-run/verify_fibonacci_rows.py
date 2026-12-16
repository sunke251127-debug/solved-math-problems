"""Exact permanent-switch formula and small-cutoff row certificates."""

from math import isqrt, comb


def fib(m):
    a, b = 0, 1
    for _ in range(m):
        a, b = b, a+b
    return a


def parts(k):
    d = 5*k*k+5*k+1
    b = 9325*k**5+28925*k**4+33890*k**3+18210*k**2+4312*k+316
    c = 2375*k**6+12500*k**5+21350*k**4+16375*k**3+6065*k**2+1415*k+272
    return d, b, c


def switch(k):
    """First length from which the unique winner is always k+1."""
    assert k > 0 and k % 2 == 0
    if k == 2:
        return 26
    r = 2*k+6
    d, b, c = parts(k)
    f = fib(r)
    lucas = f+2*fib(r-1)
    a = (11*k+7)*lucas+(15*k+13)*f
    # Ceiling of (p-q*sqrt(5))/r. The numerator is irrational.
    p, q, r = 95*d*a+10*b, 2*c, 950*d*d
    return (p-isqrt(5*q*q)-1)//r+1


def explicit(n, k):
    return sum(comb(k+2-i, i)*comb(n-k-2+i, k)
               for i in range((k+2)//2+1) if n-k-2+i >= k)


def gap(a, b, c, k):
    return (k+1)*(b*b-a*c), b*b


def cross(g, h):
    return h[0]*g[1]-g[0]*h[1]


def change(n, k):
    a, b, c, d = [explicit(n, j) for j in range(k-1, k+3)]
    return cross(gap(a, b, c, k), gap(b, c, d, k+1))


def gaps(max_k, size):
    """Rolling arrays from the bivariate generating function."""
    a = [explicit(n, 0) for n in range(size)]
    b = [explicit(n, 1) for n in range(size)]
    for k in range(1, max_k+1):
        c = [0]*size
        for n in range(3, size):
            c[n] = 2*c[n-1]-c[n-2]+b[n-2]-b[n-3]+a[n-3]
        for n in ((3*k+3)//2, 2*k+4, size-1):
            assert b[n] == explicit(n, k)
        yield k, [gap(x, y, z, k) for x, y, z in zip(a, b, c)]
        a, b = b, c


def triangle(values, turn=False):
    negative = False
    while values:
        if negative:
            assert values[0] < 0
        elif values[0] < 0:
            assert turn
            negative = True
        else:
            assert values[0] > 0
        values = [y-x for x, y in zip(values, values[1:])]
    assert turn == negative


def verify(last=199, high=500):
    assert last % 2 == 1 and high % 2 == 0 and high > last
    size = 2*high+2*(high+last)+5
    rows = {}
    tests = 0
    for k, row in gaps(high-1, size):
        if k <= last:
            rows[k] = row
        if k <= last:
            js = [j for j in range(max(1, k-2), k) if j % 2 or j == k-1]
        else:
            js = [last]
        for j in js:
            turn = j % 2 == 0
            start = max(k+3, (3*k+3)//2)
            degree = 2*(j+k)
            for n in range((3*k+3)//2, start):
                assert not turn and cross(rows[j][n], row[n]) > 0
            assert start+degree < size
            triangle([cross(rows[j][n], row[n]) for n in range(start, start+degree+1)], turn)
            tests += degree+1
            if turn:
                m = switch(j)
                assert start < m
                assert change(m-1, j) > 0 > change(m, j)
        if k-2 in rows and k-2 < last:
            del rows[k-2]
        if k % 50 == 0:
            print(f"Checked comparisons up to column {k}.", flush=True)
    N = (3*high+3)//2
    t = fib(high+3)**2
    upper = []
    for n in range(N, N+2*last+2):
        a, b = rows[last][n]
        upper.append(((n-N+1)*(t-high-1)+(high-4)*t)*b-(n-N+1)*t*a)
    triangle(upper)
    for j in range(2, last, 2):
        assert switch(j)*switch(j+4) > switch(j+2)**2
    print(f"Checked {last//2} strict log-convexity comparisons for the thresholds.")
    print(f"Checked {tests+len(upper):,} initial differences and {last//2} transitions.")


if __name__ == "__main__":
    verify()
