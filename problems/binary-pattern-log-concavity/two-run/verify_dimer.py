"""Exact checks of the local certificates and the normalized word matrix.

Use python verify_dimer.py. No Lean output is used. The local check uses
inclusion-exclusion instead of the recursive binomial evaluation. The word
check uses a suffix automaton instead of monomer/dimer decompositions.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def endpoints(h, edge, legs, activity, p, t):
    """Coefficients of L^legs times a polynomial in U and x^p."""
    def atom(m, i):
        # L^legs U^m x^(pi). Negative binomial tops contribute zero.
        return sum((-1)**j * comb(m, j) * comb(t-1-(i+j)*p, legs+m-1)
                   for j in range(m+1) if t > (i+j)*p)

    base = atom(h, 0) + (atom(h-1, 0) if edge else 0)
    single = activity * atom(h-2, 1)
    values = [base, base+single]
    if h > 2:
        mixed = activity * atom(h-3, 1) if edge else 0
        if edge:
            values.append(base+single+mixed)
        if h == 4:
            values.append(base + 2*single + mixed + activity**2 * atom(0, 2))
    return values


def polar(h, edge, legs, activity, shift, p, t):
    """Return the polarized inequalities on unordered pairs of endpoints."""
    x = endpoints(h, edge, legs, activity, p, t)
    y = endpoints(h, edge, legs, activity, p, t+1)
    if shift is None:
        z = endpoints(h, edge, legs, activity, p, t+2)
        for i, j in combinations_with_replacement(range(len(x)), 2):
            yield 2*y[i]*y[j] - x[i]*z[j] - x[j]*z[i]
        return
    pre = endpoints(h, edge, legs+1, activity, p, t)
    a = [u+2*v for u, v in zip(x, pre)]
    b = [u+2*(v+w) for u, v, w in zip(y, pre, x)]
    for i, j in combinations_with_replacement(range(len(x)), 2):
        yield ((t-shift)*(x[i]*b[j]+x[j]*b[i])
               - (t+1-shift)*(y[i]*a[j]+y[j]*a[i]))


def chart(h, q, s, x, y):
    if q == h:
        return 3+y, h*(3+y)+1+x
    if s == 0:
        p = 3+x+y
        return p, q*p+1+x
    p = 3+x
    return p, (q+1)*p+s-2


def differences(values):
    row = tuple(values)
    while row:
        yield row[0]
        row = tuple(b-a for a, b in zip(row, row[1:]))


def certificate(h, edge, legs, activity, shift):
    degree = 2*(h+legs-(shift is None))
    count = 0
    for q in range(h+1):
        for s in range(3 if q < h else 1):
            table = [[tuple(polar(h, edge, legs, activity, shift, *chart(h, q, s, x, y)))
                      for x in range(degree+1)] for y in range(1 if s else degree+1)]
            for k in range(len(table[0][0])):
                rows = [tuple(differences(t[k] for t in row)) for row in table]
                for i, col in enumerate(zip(*rows)):
                    for j, v in enumerate(differences(col)):
                        assert v >= 0, (h, edge, legs, shift, q, s, k, i, j, v)
                        count += 1
    return count


def check_charts():
    count = certificate(2, False, 4, 4, 1)
    for edge in (False, True):
        count += certificate(2, edge, 2, 1 if edge else 4, None)
        count += certificate(2, edge, 2, 1, 0)
        for h in (3, 4):
            count += certificate(h, edge, h-2, 4, None)
            count += certificate(h, edge, h, 4, 0)
    assert count == 49713, count
    print(f"Local checks passed for {count:,} integer differences.")


def literal(base, extra, n):
    hist = Counter()
    for bits in product("01", repeat=n-1):
        word = "".join(bits)+"1"
        k = sum(word.startswith(base, i) for i in range(n))
        h = sum(word.startswith(extra, i) for i in range(n))
        hist[k+h, h] += 1
    return hist


def rows(base, extra, limit):
    prefixes = {pat[:i] for pat in (base, extra) for i in range(len(pat))}
    transitions = {}
    for u in prefixes:
        for b in "01":
            s = u+b
            v = max((v for v in prefixes if s.endswith(v)), key=len)
            transitions[u, b] = v, int(s.endswith(base)), int(s.endswith(extra))
    state = {("", 0, 0): 1}
    for n in range(1, limit+1):
        nxt, hist = Counter(), Counter()
        for (u, k, h), count in state.items():
            for bit in "01":
                v, i, j = transitions[u, bit]
                nxt[v, k+i+j, h+j] += count
                if bit == "1":
                    hist[k+i+j, h+j] += count
        assert sum(hist.values()) == 2**(n-1)
        if n <= 10:
            assert hist == literal(base, extra, n)
        yield hist
        state = nxt


def evaluate(hist, limit, a, b):
    # Multiply column k by b^k. Column factors cancel in all minors.
    row = [0]*(limit+2)
    for (k, h), count in hist.items():
        row[k] += count * a**h * b**(k-h)
    return row


def test_matrix(base, extra, hist, a, b):
    p = len(extra)-2
    offset = int(base[0] != extra[0])
    d = int(base[0] == extra[0] == "1")
    r = int(base[0] == "1" and extra[0] == "0")
    limit = len(hist)
    mat = [None]+[evaluate(row, limit, a, b) for row in hist]
    if base == "10" and extra.startswith("0"):
        # Remove column scaling before checking the third-order formula.
        x, y, v = [[Fraction(mat[i][j], b**j*comb(2*i-1, j)) for j in range(3)]
                   for i in (p, p+1, p+2)]
        det = sum(x[i]*(y[(i+1)%3]*v[(i+2)%3]-y[(i+2)%3]*v[(i+1)%3]) for i in range(3))
        factor = ((p+1)*(p+2)*(2*p**2-11*p-9)+(24*p**2-42*p-90)*Fraction(a, b))
        assert 720*(2*p-1)*(2*p+1)*(2*p+3)*det == -p*(p-2)*(p+1)*factor
        assert (det < 0) == (p >= 7 or (p == 6 and 87*a > 28*b))
    mass = [1, b*(p+offset)]
    for _ in range(limit):
        mass.append(b*p*mass[-1]+a*b*mass[-2])
    pre = [0]*(limit+2)
    checked = 0
    for n in range(1, limit+1):
        x = mat[n]
        t = n+1-offset
        cap = 2*t-1-d
        top = (n-int(base[0]))//2
        assert all((v > 0) == (k <= top) for k, v in enumerate(x))
        for k in range(top+1):
            if 1 < n < limit:
                assert mat[n-1][k]*mat[n+1][k] <= x[k]**2
            if n < limit:
                y = mat[n+1]
                if k:
                    assert (t+1)*y[k]*(x[k]+2*pre[k]) <= t*x[k]*(y[k]+2*(pre[k]+x[k]))
                for l in range(k+1, (n+1-int(base[0]))//2+1):
                    assert (x[k]*y[l]*comb(cap, l)*comb(cap+2, k) >
                            x[l]*y[k]*comb(cap, k)*comb(cap+2, l))
                    checked += 1
            if k < top:
                # Critical upper bound for the adjacent ratio.
                assert (2*(k+1+d)*mass[k+r]*x[k+1] <
                        (cap-k)*mass[k+1+r]*x[k])
                if k:
                    diff = ((k+d+1)*pre[k]*x[k+1] - (k+d+2)*pre[k+1]*x[k])
                    q = b*(6*p-14)+a
                    assert 3*q*diff > (q-3*a)*x[k]*x[k+1]
        pre = [u+v for u, v in zip(pre, x)]
    return checked


def check_words(limit=32):
    minors = pairs = 0
    for p in range(3, 9):
        for base, start, i in product(("01", "10"), "01", range(1, p+2)):
            extra = start*i + str(1-int(start))*(p+2-i)
            hist = list(rows(base, extra, limit))
            for a, b in ((0, 1), (1, 3), (1, 2), (1, 1)):
                minors += test_matrix(base, extra, hist, a, b)
            pairs += 1
    print(f"Word checks passed for {pairs} pairs, four weights and {minors:,} strict minors.")


if __name__ == "__main__":
    check_charts()
    check_words()
