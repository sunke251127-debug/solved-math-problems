"""Independent tests for the all-length result. Not used by its proof.

Use ordinary word length as a second count index. For the analytic
checks, differentiate the unreversed characteristic equation, without
any variance or cumulant identities from the interval proof.
"""

from decimal import Decimal as D, localcontext
from itertools import product
from math import comb, factorial

from chain_edges import table
from chain_wide_derivatives import angular, tilt
from chain_wide_edges import rows, access, LARGE_MID, MID, SPLIT
from chain_wide_moments import compact, distant, join
from chains import counts
from edges import require
from rigorous import ONE, ZERO, S


def witnesses():
    for q, tests in (
        (2, ((26, 1, 2, 71, 1266), (25, 2, 47, 737, 7721),
             (5, 1, 1, 4, 9), (5, 1, 5, 6, 5))),
        (3, ((15, 2, 26, 167, 716), (9, 2, 15, 42, 80),
             (7, 2, 6, 15, 26), (8, 2, 21, 35, 45))),
    ):
        data = counts(q, 26)
        for j, (n, k, x, y, z) in enumerate(tests):
            require(data[j][n][k-1:k+2] == [x, y, z], j, q, n)
            s = k+int(j == 3)
            require(s*y*y < (s+1)*x*z, j, q)
    for j, data in enumerate(counts(1, 60)):
        for n in range(1, 61):
            require(all(data[n][k] == comb(n, 2*k+int(j in (0, 3)))
                        for k in range(n+1)), j, n)


def runs():
    checked = 0
    for N in range(1, 14):
        data = [counts(q, N+1)[2][N+1] for q in range(1, N+2)]
        words = [[0]*(N+2) for _ in data]
        for bits in product("01", repeat=N):
            lengths = [len(x) for x in "".join(bits).split("1") if x]
            for q, a in enumerate(words, 1):
                k = sum(min(q, r) for r in lengths)
                a[k] += 1
                checked += 1
        require(words == data, N)
        for q, a in enumerate(words, 1):
            total = sum(i*v for i, v in enumerate(a))
            require(2**(q+1)*total == (N*2**q-max(0, N-q))*2**N, N, q)
    print(f"{checked:,} capped-run counts and their means agree.")


def extraction():
    checked = 0
    limit = 100
    for q in (6, 9, 10, 14, 20, 31, 32, 33, 61, 81, 109, 115):
        ndata = counts(q, limit)
        back = table(q, limit, q*limit+1, True)
        for m, data in enumerate(rows(q, limit)):
            for j, row in enumerate(data):
                require(len(row) == q*m+1+int(j == 1))
                b = access(back, q, j, True)
                for k in range(limit-m+1):
                    n = m+k+int(j != 2)
                    a = row[k] if k < len(row) else 0
                    if 0 < n <= limit:
                        require(ndata[j][n][k] == a, "word length", q, m, j, k)
                        checked += 1
                    if m:
                        require(b(m, k) == a, "reversal", q, m, j, k)
                if m:
                    for k in range(max(0, q*m-2*q), len(row)):
                        require(b(m, k) == row[k], "upper edge", q, m, j, k)
    print(f"{checked:,} length/score positions, reversed rows and endpoint shifts agree.")


def add(a, b, s=1):
    return [x+s*y for x, y in zip(a, b)]


def mul(a, b):
    return [sum(a[i-j]*b[j] for j in range(i+1)) for i in range(5)]


def div(a, b):
    y = []
    for i, v in enumerate(a):
        y.append((v-sum(y[i-j]*b[j] for j in range(1, i+1)))/b[0])
    return y


def direct(q, y):
    """Series in u for y exp(u), through order four."""
    def power(j):
        a = y**j
        return [a*j**i/factorial(i) for i in range(5)]

    one = power(0)
    B = one
    for j in range(1, q+1):
        B = add(B, power(j))
    # Solve lambda^2 - (1+B) lambda + Q = 0 order by order.
    tau = add(one, B)
    Q = add(B, power(q), -1)
    lam = [(tau[0]+(tau[0]**2-4*Q[0]).sqrt())/2]+[D(0)]*4
    for i in range(1, 5):
        residual = add(mul(lam, add(lam, tau, -1)), Q)
        lam[i] = -residual[i]/(2*lam[0]-tau[0])
    dl = div([j*c for j, c in enumerate(lam)], lam)
    gap = add(add(lam, lam), tau, -1)
    p = div(add(lam, one, -1), gap)
    a = div(lam, gap)
    b = mul(a, power(1))
    u = add(Q, power(q-1), -1)
    ai = add(p, div(add(mul(p, u), mul(a, power(q-1))), lam))
    return dl, (ai, add(p, b), p, b)


def check_real(q, o, high):
    compact_chart = o <= 32
    p = ONE/(q+1)
    t = (-D(o)/D(q+1)).exp()
    if compact_chart:
        data = compact(p, o*ONE)
    else:
        if t < D(1)/25:
            return 0
        i = int(t*S)
        data = distant(join(i*ONE/S, (i+1)*ONE/S))
    mid = LARGE_MID if q < SPLIT else MID
    tab = tilt(data, high, mid, not compact_chart)
    R, T, inv, gi = tab[-4:]
    dl, amps = direct(q, 1/t if high else t)
    h, v = dl[1], dl[2]
    ell = max(D(1), v.sqrt())
    eps = D("1e-45")

    def encloses(interval, x):
        require(D(interval.a)/S-eps <= x <= D(interval.b)/S+eps, q, o, high, x)

    encloses(R, v/ell**2)
    encloses(inv, ell/(1+h))
    encloses(gi, v/(h*(1+h)**2))
    for radius in (45, 54):
        C, Cd, F, A, H = angular(tab, radius*ONE/100)
        require(abs(dl[3])/(3*v*ell) <= D(F.b)/S+eps, "third", q, o)
        u4 = dl[4]/(2*v*ell**2)
        require(-D(Cd.b)/S-eps <= u4 <= D(C.b)/S+eps, "fourth", q, o)
        for a in amps:
            require(abs(a[1]/a[0])/ell <= D(A.b)/S+eps, "slope", q, o)
            require(abs(a[2]/a[0])/ell**2 <= D(H.b)/S+eps, "quadratic", q, o)
    return 1


if __name__ == "__main__":
    witnesses()
    runs()
    extraction()
    with localcontext() as ctx:
        ctx.prec = 75
        checks = sum(check_real(q, o, high)
                     for q in (9, 10, 16, 25, 31, 32, 33, 55, 100, 251, 1024)
                     for o in (0, 1, 3, 4, 5, 6, 8, 12, 20, 32, 33, 40, 60)
                     for high in (False, True))
    print(f"{checks:,} independent checks of the real tilt and four amplitudes.")
