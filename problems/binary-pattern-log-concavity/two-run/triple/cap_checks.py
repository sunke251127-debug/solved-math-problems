"""Independent checks at positive weights for ../weighted-caps.md."""

from collections import deque
from itertools import product

from chains import spellings
from edges import require
from weighted_cap import locate, local, Q, S


def rows(q, num, den, length, top):
    # Scale column k by den^k. Keep only q+2 previous lengths.
    t = [[0]*(top+2) for _ in range(q+3)]
    t[0][0] = 1
    for n in range(1, length+1):
        v = [0]*(top+2)
        for k in range(min(n, top+2)):
            v[k] = 2*t[0][k]-t[1][k]
        for i in range(1, min(q, n-1)+1):
            mul = num**(i-1)*den
            prev = t[i]
            if i == q:
                for k in range(i, min(n, top+2)):
                    v[k] += mul*prev[k-i]
            else:
                prev2 = t[i+1]
                for k in range(i, min(n, top+2)):
                    v[k] += mul*(prev[k-i]-prev2[k-i])
        ans = [[], [], [], []]
        for k in range(top+1):
            base = t[0][k]-t[1][k]
            y, r = divmod(v[k+1]-2*t[0][k+1]+t[1][k+1], den)
            require(r == 0)
            ans[0].append(base+y)
            ans[1].append(base+(den*t[1][k-1] if k else 0))
            ans[2].append(v[k]-t[0][k])
            ans[3].append(t[0][k])
        yield ans
        t = [v]+t[:-1]


def literal(n, base, extra):
    for bits in product("01", repeat=n-1):
        w = "".join(bits)+"1"
        x = sum(w.startswith(base, i) for i in range(n))
        h = sum(w.startswith(a, i) for a in extra for i in range(n))
        yield x, h


def direct():
    checked = 0
    for q in range(2, 7):
        for a, b in ((2, 1), (6, 5), (3, 2)):
            for n, data in enumerate(rows(q, a, b, 9, 9), 1):
                for j in range(4):
                    for base, extra in spellings(j, q):
                        row = [0]*10
                        for x, h in literal(n, base, extra):
                            row[x+h] += a**h*b**x
                            checked += 1
                        require(row == data[j], n, base, extra)
    print(f"Compared {checked:,} literal weighted words including overlaps.")


def two():
    checked = 0
    for data in rows(2, 2, 1, 240, 240):
        for row in data[:2]:
            for k in range(1, 240):
                if row[k] > 0:
                    require(k*row[k]**2 > (k+1)*row[k-1]*row[k+1])
                    checked += 1
    print(f"Resonance q=z=2: {checked:,} supported positions.")


def band():
    # Every coefficient is nonnegative as a polynomial in the weight.
    # Thus rational endpoints enclose each unscaled count at the algebraic root.
    bound = locate()[1]
    den = 10**17
    a, b = 134896834719741984, 134896834719741985
    require(bound.a <= Q(a, den)*S < bound.a+1 and bound.b-1 < Q(b, den)*S <= bound.b)
    # Numbers of negative centers, first and last among the tested scores.
    lengths = {
        128: ((3, 7, 9), (4, 2, 9), (3, 7, 9), (4, 1, 8)),
        256: ((4, 13, 16), (4, 2, 16), (4, 13, 16), (4, 1, 15)),
        512: ((6, 26, 31), (5, 2, 30), (6, 26, 31), (3, 1, 28)),
        1024: ((10, 51, 60), (7, 2, 58), (8, 52, 59), (4, 1, 56)),
        2048: ((13, 104, 116), (9, 2, 114), (11, 105, 115), (5, 1, 111)),
    }
    N, K = max(lengths), 220
    low = rows(4, a, den, N, K)
    high = rows(4, b, den, N, K)
    for n, (lo, hi) in enumerate(zip(low, high, strict=True), 1):
        if n not in lengths:
            continue
        runs = []
        for j in range(4):
            missed = []
            for k in range(1, min(K-1, (4*n-(4, 3, 0, 4)[j])//5)+1):
                s = k+int(j == 3)
                x, y = lo[j], hi[j]
                require(0 < x[k] <= y[k])
                if s*x[k]**2 > (s+1)*y[k-1]*y[k+1]:
                    continue
                require(s*y[k]**2 < (s+1)*x[k-1]*x[k+1], n, j, k)
                missed.append(k)
            expected = lengths[n][j]
            require((len(missed), missed[0], missed[-1]) == expected)
            runs.append(missed)
        print(f"n={n}, checked through support or k={K-1}:", runs)


def adjusted():
    # At the predicted half-frequency displacement, use enclosures of the
    # algebraic weights, with no floating-point estimate of a determinant.
    (alpha, curvature, _, slope, _, _), constants = local(*locate())
    den = 10**16
    expected = ((0, 0, 28, 35, 42), (22, 27, 0, 0, 42),
                (0, 27, 0, 35, 42), (21, 26, 0, 0, 0))
    y0 = locate()[1]
    for j, c in enumerate(constants):
        hits = []
        for n in (384, 480, 512, 640, 768):
            y = y0+c[3]/n-(c[5]+curvature/32)/slope/(n*n)
            a, b = y.a*den//S, -(-y.b*den//S)
            K = (alpha.b*n)//S+7
            lo, hi = (deque(rows(4, num, den, n, K), maxlen=1)[0][j]
                      for num in (a, b))
            bad = []
            for k in range(3, K):
                s = k+int(j == 3)
                if s*lo[k]**2 > (s+1)*hi[k-1]*hi[k+1]:
                    continue
                require(s*hi[k]**2 < (s+1)*lo[k-1]*lo[k+1])
                bad.append(k)
            hits.append(bad)
        require(hits == [[k] if k else [] for k in expected[j]])
        print("Half-frequency sample", j+1, hits)


if __name__ == "__main__":
    direct()
    two()
    band()
    adjusted()
