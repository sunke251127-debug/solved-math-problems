"""Independent integer checks for small-pattern-sign.md.

Run with Python 3 in two-run/. The formal polynomial check uses eight
independent indeterminates. The literal check uses only suffix states
and the two overlapping patterns, then compares with (3) and (12).
"""

from collections import Counter
from functools import lru_cache
from math import comb

from check_index import literal_rows


def mono(name):
    return Counter({name: 1})


def mul(*args):
    out = mono("")
    for a in args:
        new = Counter()
        for i, u in out.items():
            for j, v in a.items():
                new["".join(sorted(i+j))] += u*v
        out = new
    return out


def total(*args):
    out = Counter()
    for a in args:
        out.update(a)
    return out


def scale(k, p):
    return Counter({s: k*v for s, v in p.items()})


def check_transfer(rows=9):
    # u encodes the row, z the weight. Six other markers are independent.
    ax, ay, bx, by, cx, cy, u, z = map(mono, "aAbBcCuz")
    one = mono("")

    def plain(a, b, c):
        prev, cur = Counter(), one
        words = []
        for _ in range(rows+2):
            words.append(total(cur, mul(c, prev)))
            prev, cur = cur, total(mul(a, cur), mul(z, b, prev))
        return words

    hx, hy = plain(ax, bx, cx), plain(ay, by, cy)
    square = total(*(mul(mono("u"*j), hx[j], hy[j]) for j in range(rows+1)))
    left = total(*(mul(mono("u"*j), hx[j-1], hy[j+1]) for j in range(1, rows+1)))
    right = total(*(mul(mono("u"*j), hy[j-1], hx[j+1]) for j in range(1, rows+1)))
    twice = total(scale(2, square), scale(-1, left), scale(-1, right))
    x, y = mul(u, z, bx), mul(u, z, by)
    a, b = total(ax, mul(x, ay)), total(ay, mul(y, ax))
    j = total(one, scale(-1, mul(x, y)))
    gap = total(a, scale(-1, b))
    eq4 = total(mul(j, j, square), scale(-1, mul(u, a, b, square)),
                scale(-1, mul(j, total(one, mul(u, cx, cy)))),
                scale(-1, mul(u, total(mul(cx, b), mul(cy, a)))))
    eq5 = total(mul(j, j, twice), mul(u, gap, gap, square))
    for key, value in eq4.items():
        if key.count("u") <= rows:
            assert value == 0, (key, value)
    for key, value in eq5.items():
        if key.count("z")+2 <= key.count("u") <= rows:
            assert value == 0, (key, value)
    print(f"Two polynomial identities through row {rows} in eight variables.")


def product(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def balanced(a):
    return a == a[::-1] and all(a[i] <= a[i+1] for i in range(len(a)//2))


def kernel(p, q, n):
    shift = p-q
    coeff = [1]*p
    if q == 2:
        coeff = product(coeff, coeff)

    def f(i):
        return max(0, i-shift+1)

    def g(i):
        return sum(c*max(0, i+1-j) for j, c in enumerate(coeff))

    return [f(i)*g(n-i)+g(i)*f(n-i) for i in range(n+1)]


def check_kernels():
    exceptional = {(3, 1): {2: [1, 0, 1]},
                   (4, 2): {2: [1, 0, 1]},
                   (4, 1): {3: [1, 0, 0, 1], 4: [2, 3, 0, 3, 2]}}
    for p in (2, 3, 4):
        for q in (1, 2):
            b = max(p-q, q*(p-1))
            bad = {}
            for n in range(2*b+5):
                a = kernel(p, q, n)
                if not balanced(a):
                    bad[n] = a
            assert bad == exceptional.get((p, q), {})
    assert kernel(4, 2, 3) == [2, 4, 4, 2]
    for n, expected in ((4, [3, 5, 4, 5, 3]), (5, [12, 27, 33, 33, 27, 12])):
        out = [0]*(n+1)
        for j in range(n+1):
            v = product(kernel(4, 1, j), [min(4, n-j)]*(n-j+1))
            out = [a+b for a, b in zip(out, v)]
            i = n-j-3
            if i >= 0:
                k0 = [min(l, 4)+min(j-l, 4) for l in range(j+1)]
                e = [(l+1)*(i+1-l) for l in range(i+1)]
                v = product(product(k0, e), [1]*4)
                out = [a+2*b for a, b in zip(out, v)]
        assert out == expected, out
    power = [1]
    for m in range(1, 33):
        prev, power = power, product(power, [1, 0, 1])
        for a in range(1, 33):
            v = product(power, [1]*(2*a+1))
            w = product(product(prev, [1, 2, 2, 1]), [1]*(2*a))
            assert balanced([i+m*j for i, j in zip(v, w)])
            assert balanced([(a+1)*i+m*j for i, j in zip(v, w)])
    print("All exceptional slices, both boundary slices and 1024 parity comparisons.")


@lru_cache(maxsize=None)
def coefficient(p, s, q, slack):
    """Coefficient of (1-x)^(-s-1) times (1+...+x^(p-1))^q."""
    if slack < 0:
        return 0
    return sum((-1)**i*comb(q, i)*comb(s+q+slack-p*i, s+q)
               for i in range(min(q, slack//p)+1))


def formula(p, n, k, e, rho, d):
    ans = Counter()
    for h in range(e+1):
        r, s = k+rho-h, k+d
        for i in range(r//2+1):
            slack = n-s-r-e-(p-2)*i
            ans[i] += comb(r-i, i)*coefficient(p, s, r-2*i, slack)
    return +ans


def times(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i+j] += x*y
    return out


def check_words(limit=48):
    cases = [("10", "0", 1, 1, 0), ("01", "1", 1, 0, 0),
             ("01", "0", 0, 0, 0), ("10", "1", 0, 0, 1)]
    centers = flips = 0
    for p in (2, 3, 4):
        for base, first, e, rho, d in cases:
            last = str(1-int(first))
            rows = literal_rows(base, first+last*(p+1), limit)
            for i in range(2, p+2):
                assert rows == literal_rows(base, first*i+last*(p+2-i), limit)
            for n in range(1, limit+1):
                for k in range(n+2):
                    assert rows.get((n, k), {}) == formula(p, n, k, e, rho, d)
            for (n, k), middle in rows.items():
                if k == 0:
                    continue
                centers += 1
                r = k+rho
                det = times(middle, middle)
                det.subtract(times(rows.get((n, k-1), {}), rows.get((n, k+1), {})))
                assert det[0] > 0 and all(t <= r and (v >= 0 or t == r)
                                          for t, v in det.items())
                l = r//2
                condition = r % 2 and n >= e+d-rho+(p+2)*(l+1)
                assert (det[r] < 0) == bool(condition)
                if condition:
                    flips += 1
                    assert (k+1)**2*(-det[r]) <= 4*middle[l]**2
    for p in range(5, 26):
        n = p+6
        rows = literal_rows("10", "1"+"0"*(p+1), n)
        det = times(rows[n, 4], rows[n, 4])
        det.subtract(times(rows[n, 3], rows[n, 5]))
        assert det[1] < 0 and max(rows[n, 4]) == 0
    failures = 0
    for p in range(5, 10):
        for base, first, e, rho, d in cases:
            last = str(1-int(first))
            for length in (1, p+1):
                extra = first*length + last*(p+2-length)
                rows = literal_rows(base, extra, limit)
                for m in range(4):
                    for k in (2*m+3-rho, 2*m+4-rho):
                        n = k+d+k+rho+(p-2)*m+p-3
                        if n > limit:
                            continue
                        lo, mid, hi = (rows[n, i] for i in (k-1, k, k+1))
                        assert (max(lo), max(mid), max(hi)) == (m+1, m, m)
                        assert 2*m+1 < k+rho
                        det = times(mid, mid)
                        det.subtract(times(lo, hi))
                        assert det[2*m+1] == -lo[m+1]*hi[m] < 0
                        failures += 1
    print(f"{failures} negative top coefficients at degrees one through seven, odd only.")
    print(f"{centers} centers through length {limit}, all splits and directions. "
          f"{flips} sign changes and 21 linear counterexamples.")


if __name__ == "__main__":
    check_transfer()
    check_kernels()
    check_words()
