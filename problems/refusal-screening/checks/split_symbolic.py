"""An all-parameter polynomial certificate for the missing-pair inequality.

Run python3 split_symbolic.py to check the stored subdivisions. The optional
--generate mode reconstructs the same instructions on stdout. No sampled
values, graph enumeration, floating point or solver calls in the proof.
See the companion proof for the reduction to the single scalar inequality in Section 8.
"""

import sys
from collections import Counter
from itertools import permutations
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit("This verifier requires assertions. Run without -O.")

NVAR = 6


class P(dict):
    """Sparse integer polynomial. The six exponents are base-16 digits.
    Total degree never exceeds six, so the digits cannot carry.
    """

    def __add__(self, b):
        if isinstance(b, int):
            b = {0: b}
        c = P(self)
        for k, v in b.items():
            u = c.get(k, 0) + v
            if u:
                c[k] = u
            elif k in c:
                del c[k]
        return c

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.items()})

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, int):
            return P({k: v * b for k, v in self.items()}) if b else P()
        c = {}
        for k, v in self.items():
            for j, u in b.items():
                a = k + j
                c[a] = c.get(a, 0) + v * u
        return P({k: v for k, v in c.items() if v})

    __rmul__ = __mul__

    @property
    def t(self):
        return self.get(0, 0)

    def vs(self):
        return tuple(i for i in range(NVAR) if 1 << (4 * i) in self)

    def __floordiv__(self, b):
        assert all(v % b == 0 for v in self.values())
        return P({k: v // b for k, v in self.items()})


def var(j):
    assert 0 <= j < NVAR
    return P({1 << (4 * j): 1})


def const(n=0):
    return P({0: n}) if n else P()


def shifts(f, j):
    """Substitute 0 and then 1 + the same indeterminate for indeterminate j."""
    a = 1 << (4 * j)
    g = P()
    h = {}
    for k, v in f.items():
        b = k // a % 16
        if b == 0:
            g[k] = v
        for i in range(b + 1):
            r = k - i * a
            h[r] = h.get(r, 0) + v * comb(b, i)
    return g, P({k: v for k, v in h.items() if v})


def splits(d, j):
    return tuple(dict(zip(d, z)) for z in zip(*(shifts(f, j) for f in d.values())))


S = 120


def row(x, K, eta, t, q, large, flex):
    """Return S*t*r*a, S*t*g, S*t*q*k and r. Here x = B-1,
    K = 2s-t+1, eta denotes S*t times the chosen lower bound for eta.
    The denominator r is x in the large-row rule and one otherwise.
    """
    # Large rows in main parts use the unmodified coefficient.
    # In boundary parts the order also fixes the test x >= q.
    if large == 2:
        g = 2 * S * t * x * x - S * (K * t + 2) * x + eta - S * q * (x + 1)
        return (2 * S * t * x - S * q, g, S * q, x)
    if large:
        g = S * t * x * x - 60 * (K * t + 2) * x + 60 * (K + 2) * t + 120 + eta
        return (S * t * x + 60 * (K + 2) * t + 120, g, S * q, x)
    g = 2 * S * t * x * x - S * (K * t + 2) * x + eta
    if not flex or not x.t:
        assert not flex or not x
        return 2 * S * t, g, 2 * S * q, 1
    assert len(x) == 1 and x.t <= 4
    c = g // (x.t + 1)
    # These branch tests also check the coefficientwise signs.
    assert all(v >= 0 for v in c.values())
    if (c - S * t).t >= 0:
        assert all(v >= 0 for v in (c - S * t).values())
        c = S * t
    else:
        assert all(v <= 0 for v in (c - S * t).values())
    if (c - S * q).t >= 0:
        assert all(v >= 0 for v in (c - S * q).values())
        k = S * q
    else:
        assert all(v <= 0 for v in (c - S * q).values())
        k = 2 * S * q - c
    return 2 * S * t - c // x.t, g - c * (x.t + 1), k, 1


def formula(d, LX, LY, mx, my, flex):
    """Multiply the gap by 120*t*q*h*r*s. Integer coefficients only."""
    x, y, z, h, N, K = map(d.__getitem__, "xyzhnD")
    q = h + N
    t = q + 1
    u = x - z
    v = y - z
    if flex:
        b = (K.t + 2) // 4
        eta = S * b * ((K - 2 * b) * t + 2)
    else:
        eta = 15 * (K * K - 4) * t + 60 * (K + 2)
    a, g, k, r = row(x, K, eta, t, q, LX, flex)
    c, b, j, s = row(y, K, eta, t, q, LY, flex)
    tmp = h * (S * t * q * (h + K + 2 - x - y) - k * u - j * v)
    tmp = tmp + g * q + b * h + S * q * q * N * v
    f = tmp * r * s
    assert all(c >= 0 for c in ((h - v) if mx else (v - h)).values())
    assert all(c >= 0 for c in ((h - u) if my else (u - h)).values())
    if mx:
        f = f - a * u * (h - v) * s * q
    if my:
        f = f - c * v * (h - u) * r * q
    return f


def seeds(big):
    """Parametrize all admissible parts by ordered nonnegative integers.

    The coordinates are x,y,z,h,n and K. Here z = |Si intersect Sj|-1,
    n = q-h. A coordinate with negative z has z=-1. Otherwise order z
    together with x,y. Leave n independent. L is the row
    threshold for the unbounded ranges of K. The ordered list uses
    successive gaps. Add one on each descent of the tie order zmxyL.
    """

    # minus: h >= x+y-z. mid: m = x+y-z-h between 0 and max(x,y).
    # high: m = h+z <= min(x,y). Boundary overlaps are harmless.
    for mode in ["minus", "mid", "high"]:
        for rz in [False, True]:
            for seq in permutations(
                "xy"
                + ("z" if rz else "")
                + ("m" if mode != "minus" else "")
                + ("L" if big else "")
            ):
                seq = "".join(seq)
                i = seq.index
                if rz and i("z") > min(i("x"), i("y")):
                    continue
                if mode == "high" and (
                    i("m") > min(i("x"), i("y")) or (rz and i("m") < i("z"))
                ):
                    continue
                if mode == "mid" and i("m") > max(i("x"), i("y")):
                    continue

                # h-v >= 0 on the x side exactly when m <= x in the
                # middle region. At equality either formula is valid.
                def earlier(a, mode=mode, i=i):
                    return mode == "minus" or mode == "mid" and i("m") < i(a)

                d = {}
                l = const()
                for j, a in enumerate(seq):
                    if j and "zmxyL".index(seq[j - 1]) > "zmxyL".index(a):
                        l += 1
                    l += var(j)
                    d[a] = l
                j = len(seq)
                if not rz:
                    d["z"] = const(-1)
                d["n"] = var(j)
                j += 1
                x, y, z = d["x"], d["y"], d["z"]
                if mode == "minus":
                    h = x + y - z + var(j)
                elif mode == "mid":
                    h = x + y - z - d["m"]
                else:
                    h = d["m"] - z
                d["h"] = h
                if mode == "high":
                    assert (h - (x - z)).t <= 0 and (h - (y - z)).t <= 0
                if big:
                    LX = i("x") > i("L")
                    LY = i("y") > i("L")
                else:
                    LX = LY = None
                yield mode + seq, d, LX, LY, earlier("x"), earlier("y")


def regions(d, D, special):
    """Split an affine parametrization at its finite thresholds.

    If a lower threshold is not yet met, split a variable with positive
    coefficient into zero or one more than a free natural. A constant
    below threshold gives no branch. All selected forms are monotone.
    """
    x = d["x"]
    y = d["y"]
    h = d["h"]
    n = d["n"]
    q = h + n

    def split(f):
        assert all(
            k == 0 or (v > 0 and k in [16**j for j in range(NVAR)])
            for k, v in f.items()
        )
        if f.vs():
            for dd in splits(d, f.vs()[0]):
                yield from regions(dd, D, special)

    if h.t < 1:
        yield from split(h)
        return
    if q.t < 3:
        yield from split(q)
        return
    # The boundary parts handle n <= 1 with x or y zero.
    if not special and (not x.t or not y.t) and n.t < 2:
        yield from split(n + x if not x.t else n + y)
        return
    if D >= 5:
        L = d["L"]
        if L.t < 4:
            yield from split(L)
            return
        # Cases 5 and 6 denote all odd K >= 5 and even K >= 6.
        d["D"] = L * 2 - 2 - D % 2
    else:
        for a in [x, y]:
            if a.t <= D // 2 + 2 and a.vs():
                yield from split(a)
                return
        d["D"] = const(D)
    yield d


def allregions(D):
    for seq, d, LX, LY, mx, my in seeds(D >= 5):
        for dd in regions(d, D, False):
            if D <= 4:
                LX = dd["x"].t > D // 2 + 2
                LY = dd["y"].t > D // 2 + 2
            yield seq, dd, LX, LY, mx, my, D <= 4


def rim(D):
    """One zero row parameter and n in {0,1}.
    Order q and the remaining row by value, then L if it varies.
    Ties use q before the row before L. A row at least q and
    larger than L uses the second parameter choice.
    """
    for empty in "xy":
        for n in [0, 1]:
            for z in [-1, 0]:
                for seq in permutations("qrL" if D >= 5 else "qr"):
                    value = const()
                    old = -1
                    data = {}
                    for j, key in enumerate(seq):
                        cur = "qrL".index(key)
                        value += var(j) + int(old > cur)
                        data[key] = value
                        old = cur
                    d = {"x": const(), "y": const(), "n": const(n),
                         "z": const(z), "h": data["q"] - n}
                    other = "y" if empty == "x" else "x"
                    d[other] = data["r"]
                    if D >= 5:
                        d["L"] = data["L"]

                    def finish(dd):
                        f = dd["h"] - dd[other] + z
                        if f.t < 0 and any(f[j] > 0 for j in f if j != 0):
                            assert all(f[j] > 0 for j in f if j != 0)
                            for child in splits(dd, f.vs()[0]):
                                yield from finish(child)
                            return
                        mx, my = [all(v >= 0 for v in (dd["h"] - dd[i] + z).values())
                                  for i in "yx"]
                        L = dd["L"].t if D >= 5 else D // 2 + 2
                        large = dd[other].t > L
                        wide = seq.index("q") < seq.index("r")
                        kind = 2 if large and wide else int(large)
                        yield ("".join(seq), dd, kind if other == "x" else 0,
                               kind if other == "y" else 0, mx, my, D <= 4)

                    for dd in regions(d, D, True):
                        yield from finish(dd)


def calc(d):
    x, y, z, h, N, K = (d[a].t for a in "xyzhnD")
    return x, y, z, h, N, K


def deg(k, j):
    return (k >> (4 * j)) & 15


def weight(k):
    return sum(deg(k, j) for j in range(NVAR))


def line(k):
    return [j for j in range(NVAR) if deg(k, j)]


def neg(f):
    return [k for k, v in f.items() if v < 0]


def order(f, i, j):
    """Replace variable i with the sum of i and j, covering i >= j."""
    a = 1 << (4 * i)
    b = 1 << (4 * j)
    g = {}
    for k, v in f.items():
        r = deg(k, i)
        for z in range(r + 1):
            m = k + (b - a) * z
            g[m] = g.get(m, 0) + comb(r, z) * v
    return P({k: v for k, v in g.items() if v})


def verify(f, codes, counts):
    """Preorder tree. '.' is a coefficient check, sI splits at zero,
    IJ compares variables I,J in both orders. Consume exactly one tree.
    """
    node = next(codes)
    if node == ".":
        assert f.t > 0 and not neg(f)
        counts["positive"] += 1
        return
    j = int(next(codes))
    assert 0 <= j < NVAR
    if node == "s":
        counts["shift"] += 1
        a, b = shifts(f, j)
    else:
        i = int(node)
        assert 0 <= i < NVAR and i != j
        counts["order"] += 1
        a, b = order(f, i, j), order(f, j, i)
    verify(a, codes, counts)
    verify(b, codes, counts)


def zero_face(f, d):
    """Every active variable is forced to vanish, even on a shared boundary."""
    assert f.t == 0 and not neg(f)
    assert calc(d) == (1, 1, -1, 3, 0, 1)
    for key in "xyzhnD":
        for i in d[key].vs():
            assert any(k > 0 and line(k) == [i] and a > 0 for k, a in f.items())


# The following search only generates instructions. The verifier above
# does not assume anything about the success or completeness of the search.
def cost(f):
    return sum(-v for v in f.values() if v < 0)


def proof(f, depth=10):
    if f.t <= 0:
        return None
    if not neg(f):
        return "."
    if not depth:
        return None
    k = max(neg(f), key=lambda i: (weight(i), -f[i], i))
    ids = line(k)
    options = []
    for i in ids:
        for j in ids:
            if i < j:
                a = order(f, i, j)
                b = order(f, j, i)
                options.append((cost(a) + cost(b), f"{i}{j}", a, b))
        a, b = shifts(f, i)
        options.append((cost(a) + cost(b), f"s{i}", a, b))
    score, n, a, b = min(options)
    if score > cost(f):
        return None
    v = proof(a, depth - 1)
    if v:
        w = proof(b, depth - 1)
        if w:
            return n + v + w


def fallback(f):
    g = proof(f)
    if g:
        return g
    for i in range(NVAR):
        if not any(deg(k, i) for k in f):
            continue
        a, b = shifts(f, i)
        v = proof(a)
        if v:
            w = proof(b)
            if w:
                return f"s{i}" + v + w


def generate(f):
    tree = fallback(f)
    if tree:
        return tree
    ids = sorted({j for k in f for j in line(k)})
    for i in ids:
        a, b = shifts(f, i)
        v = fallback(a)
        if v and (w := fallback(b)):
            return f"s{i}" + v + w
        for j in ids:
            if i > j:
                v = fallback(order(f, i, j))
                if v and (w := fallback(order(f, j, i))):
                    return f"{i}{j}" + v + w
    raise ValueError("No subdivision found")


def run(build=False):
    filename = Path(__file__).with_name("split_trees.txt")
    proofs = {}
    if not build:
        for line_in in filename.read_text(encoding="ascii").splitlines():
            name, code = line_in.split()
            assert name not in proofs
            proofs[name] = code
    counts = Counter()
    for special in [False, True]:
        for D in range(1, 7):
            label = ("B" if special else "A") + str(D)
            for num, (_, d, *data) in enumerate(rim(D) if special else allregions(D), 1):
                name = f"{label}-{num}"
                f = formula(d, *data)
                assert all(weight(k) <= 6 for k in f)
                counts[label] += 1
                if not f.t:
                    assert not special
                    zero_face(f, d)
                    counts["exceptional"] += 1
                    continue
                if not neg(f):
                    assert f.t > 0
                    counts["positive"] += 1
                    continue
                if build:
                    code = generate(f)
                    print(name, code)
                else:
                    code = proofs.pop(name)
                counts["trees"] += 1
                it = iter(code)
                verify(f, it, counts)
                assert next(it, None) is None
    assert not proofs
    assert counts["exceptional"] == 2
    print(
        "All integer polynomial checks passed.",
        dict(sorted(counts.items())),
        file=sys.stderr if build else sys.stdout,
    )


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--generate"]):
        raise SystemExit("Use no arguments or --generate")
    run(bool(sys.argv[1:]))
