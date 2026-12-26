"""Integer checks for the ultra-log-concavity proof in 07-search-ulc.md.

Only the small-s charts are needed for the theorem. The other two checks
compare against independent literal counts and sample the kernel bound.
Uses only the Python standard library.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import accumulate
from math import comb

from finite import row, diff, CASES


def chart(r, s, e, i):
    deg = 2*(r+s)-4*i
    tests = pieces = 0

    def at(t, p):
        a, b, c = row(r, s, M*p+t, p, e)[i-1:i+2]
        return i*(r-i)*b*b-(i+1)*(r-i+1)*a*c

    for M in range(1, r+1):
        if M < r:
            for t in (0, 1):
                ds = diff([at(t, 2+v) for v in range(deg+1)])
                assert min(ds) >= 0, (r, s, e, i, M, t)
                tests += len(ds)
                pieces += 1
            grid = [diff([at(2+u, 3+u+v) for v in range(deg+1-u)]) for u in range(deg+1)]
        else:
            grid = [diff([at(u, 2+v) for v in range(deg+1-u)]) for u in range(deg+1)]
        for v in range(deg+1):
            ds = diff([line[v] for line in grid[:deg+1-v]])
            assert min(ds) >= 0, (r, s, e, i, M, v)
            tests += len(ds)
        pieces += 1
    assert tests == 2*(r-1)*(deg+1)+r*comb(deg+2, 2)
    return pieces, tests


def small():
    print('s  r  marker  pieces  differences')
    pieces = tests = 0
    for s in range(3, 7):
        for r in range(4, s+2):
            for e in (0, 1):
                a = [chart(r, s, e, i) for i in range(1, r//2)]
                u, v = (sum(x) for x in zip(*a))
                pieces += u
                tests += v
                print(s, r, e, u, v)
    print('PASS all small-s charts', pieces, tests)


def conv_S(v, p):
    a = list(accumulate(v))
    return a[:p]+[x-y for x, y in zip(a[p:], a)]


def sample_kernel():
    tests = 0
    for p in range(2, 22):
        for s in range(7, 16):
            z = 8*p+3
            v = [comb(s+t, s) for t in range(z)]
            for _ in range(9):
                w = conv_S(v, p)
                for a in (0, 1, 3):
                    # F is U^(s+1) S^q times (a+3x S).
                    f = [a*t+3*h for t, h in zip(v, [0]+w)]
                    b = conv_S(conv_S(f, p), p)[p-2:]
                    c = conv_S(conv_S(b, p), p)[p-2:]
                    for x, y, h in zip(f, b, c):
                        assert (3*s-6)*x*h <= (3*s-1)*y*y
                        tests += 1
                v = w
    print('PASS independent kernel samples', tests)


@lru_cache(None)
def coefficients(n, k, p, direction):
    e, sh, d = CASES[direction]
    r, s = k+sh, k+d
    w = row(r, s, n-e, p, e)
    for i in range(1, len(w)-1):
        assert i*(r-i)*w[i]**2 >= (i+1)*(r-i+1)*w[i-1]*w[i+1]
    return {i: c for i, c in enumerate(w) if c}


def literal():
    groups = triples = 0
    for p in range(1, 9):
        for a in range(1, p+2):
            b = p+2-a
            up, down = '0'*a+'1'*b, '1'*a+'0'*b
            for direction, (base, extra) in enumerate(
                    [('10', down), ('01', up), ('01', down), ('10', up)]):
                pre = {w[:i] for w in (base, extra) for i in range(len(w))}
                trans = {}
                for s in pre:
                    for bit in '01':
                        t = s+bit
                        state = max((u for u in pre if t.endswith(u)), key=len)
                        hit = int(t.endswith(extra))
                        trans[s, bit] = state, int(t.endswith(base))+hit, hit
                prev = {('', 0, 0): 1}
                for n in range(1, 33):
                    new = defaultdict(int)
                    cols = defaultdict(lambda: defaultdict(int))
                    for (s, k, i), v in prev.items():
                        for bit in '01':
                            state, g, h = trans[s, bit]
                            new[state, k+g, i+h] += v
                            if bit == '1':
                                cols[k+g][i+h] += v
                    prev = new
                    assert sum(sum(w.values()) for w in cols.values()) == 2**(n-1)
                    for k in range(1, n+1):
                        assert cols[k] == coefficients(n, k, p, direction)
                        if cols[k]:
                            groups += 1
                            triples += max(0, len(cols[k])-2)
    print('PASS literal splits, supported rows and internal triples', groups, triples)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    small()
    sample_kernel()
    literal()
