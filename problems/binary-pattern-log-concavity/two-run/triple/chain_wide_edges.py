"""Infinite q by piecewise Newton interpolation. See chains-uniform.md."""

from chain_edges import delta, table
from edges import differences, require

LOW = 112
HIGH = 105
MID = 56
LARGE_MID = 112
SPLIT = 32


def rows(q, limit):
    """Generate all four score polynomials with just two previous rows."""
    t, t0, p = [1], [], [1]
    yield [1], [1, 1], p, t
    for m in range(1, limit+1):
        # P_m = Q P_{m-1} + y^q T_{m-1}
        v = []
        running = 0
        for i in range(q*m+1):
            if i < len(p):
                running += p[i]
            if i >= q:
                running -= p[i-q]
                v.append(running+t[i-q])
            else:
                v.append(running)
        w = [v[i]+t[i] for i in range(len(t))]+v[len(t):]
        # S_m^I = 2 P_m - y^q T_{m-1} + y^(q-1) T_{m-2} for m >= 1.
        a = [2*u for u in v]
        for i, x in enumerate(t):
            a[q+i] -= x
        for i, x in enumerate(t0):
            a[q-1+i] += x
        b = [v[0]]+[u+x for u, x in zip(v[1:], w)]+[w[-1]]
        yield a, b, v, w
        t0, t, p = t, w, v


def newton(v):
    while v:
        yield v[0]
        v = [a-b for a, b in zip(v[1:], v)]


def short_rows():
    """Certify all q >= 6, 2 <= m < MID. The final column needs no check."""
    gens = {q: rows(q, MID) for q in range(6, 6+2*(MID-1))}
    left = {q: next(gen) for q, gen in gens.items()}
    cur = {q: next(gen) for q, gen in gens.items()}
    seams = gaps = 0
    for m in range(1, MID):
        right = {q: next(gen) for q, gen in gens.items()}
        d = 2*m
        for j in range(4):
            def gap(q, k):
                s = k+int(j == 3)
                v = left[q][j]
                return s*cur[q][j][k]**2-(s+1)*right[q][j][k-1]*v[k+1]

            for r in range(m):
                for c in range(1 if not r else -2, 3):
                    if r == m-1 and c >= int(j == 1):
                        continue
                    a = [gap(q, r*q+c) for q in range(6, 6+d)]
                    require(a[0] > 0 and min(newton(a)) >= 0, m, j, r, c)
                    seams += d
                if r == m-1:
                    continue
                # x + y <= d - 1 suffices for total degree <= d - 1.
                a = [list(newton([gap(6+x+y, r*(6+x+y)+3+x) for x in range(d-y)]))
                     for y in range(d)]
                require(a[0][0] > 0, m, j, r)
                for i in range(d):
                    require(min(newton([a[l][i] for l in range(d-i)])) >= 0, m, j, r, i)
                    gaps += d-i
        left, cur = cur, right
    print(f"All q >= 6: {seams:,} seam and {gaps:,} interior coefficients.", flush=True)
    return seams, gaps


def extra_rows():
    """For 9 <= q < SPLIT use the larger threshold LARGE_MID."""
    count = 0
    for q in range(9, SPLIT):
        gen = rows(q, LARGE_MID)
        left, cur = next(gen), next(gen)
        for m in range(1, LARGE_MID):
            right = next(gen)
            if m >= MID:
                for j, (v, w, u) in enumerate(zip(left, cur, right)):
                    for k in range(1, len(v)-1):
                        s = k+int(j == 3)
                        require(s*w[k]**2 > (s+1)*u[k-1]*v[k+1], q, j, m, k)
                        count += 1
            left, cur = cur, right
    print(f"9 <= q < {SPLIT}: {count:,} additional positions.", flush=True)
    return count


def access(data, q, j, reverse):
    def t(m, k):
        if k < 0 or k > q*m:
            return 0
        return data[m][q*m-k if reverse else k]

    def b(m, k):
        if j == 0:
            return 2*(t(m, k)-t(m-1, k))-t(m-1, k-q)+t(m-2, k-q+1)
        if j == 1:
            return t(m, k)+t(m, k-1)-t(m-1, k)
        if j == 2:
            return t(m, k)-t(m-1, k)
        return t(m, k)
    return b


def edges():
    lo = hi = 0
    for q in range(9, LOW+3):
        data = table(q, MID+2*LOW+1, LOW+1, False)
        for j in range(4):
            b = access(data, q, j, False)
            e = int(j == 3)
            # q >= k+3 all give the same three neighbor coefficients.
            for k in range(max(1, q-3), LOW):
                v = [delta(b, e, m, k) for m in range(MID, MID+2*(k+e)+1)]
                lo += differences(v, (q, j, k, "low"))
    for q in range(9, HIGH):
        data = table(q, MID+2*HIGH+3, HIGH+q+3, True)
        for j in range(4):
            b = access(data, q, j, True)
            e, shift = int(j == 3), int(j == 1)
            for d in range(q+1, HIGH+shift):
                v = [delta(b, e, m, q*m+shift-d) for m in range(MID, MID+2*d+2)]
                hi += differences(v, (q, j, d, "high"))
    print(f"All q >= 9: {lo:,} low and {hi:,} high coefficients.", flush=True)
    return lo, hi


if __name__ == "__main__":
    short_rows()
    extra_rows()
    edges()
