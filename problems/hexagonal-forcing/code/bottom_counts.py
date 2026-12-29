"""Decode an extremal forcing histogram from just its bottom count.

Standard library only. Run without options for the certificate cross-check.
The full theorem is in formal/twelve/BottomLaw.lean. The short table is
indexed from the first nonzero coefficient.
"""
import argparse
from itertools import combinations_with_replacement
import json
from pathlib import Path

from word_moments import counts

DATA = Path(__file__).resolve().parents[1] / "data" / "joint_chain.json"
SHORT = {
    1: [[2]],
    2: [[8, 4]],
    3: [[24, 20]],
    4: [[30, 62, 34, 2], [64, 64]],
    5: [[62, 126, 66, 2]],
    6: [[126, 254, 130, 2]],
}


def add(*args):
    out = [0] * max(map(len, args))
    for p in args:
        for j, a in enumerate(p):
            out[j] += a
    return out


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a * b
    return out


def histogram(w):
    """Coefficient lists for WordStride, starting at degree k."""
    m = 2**(w[0]+1)
    a, b = mul([2, 4, 2], [3*m-1, 1]), [2*m, 2*m]
    for d in w[1:]:
        g = add(mul(a, [28, 92, 124, 76, 16]), mul(b, [40, 112, 144, 96, 24]))
        a, b = (
            add(mul(a, [24, 80, 116, 84, 28, 4]),
                mul(b, [34, 98, 136, 104, 38, 6]), mul(g, [2**d-1])),
            mul([2**d], add(mul(a, [8, 24, 24, 8]), mul(b, [12, 28, 28, 12]))),
        )
    return add(a, mul(b, [1, 1]))


def bottom(w):
    m = 2**(w[0]+1)
    a, b = 6*m-2, 2*m
    for d in w[1:]:
        a, b = (24*a + 34*b + (2**d-1)*(28*a + 40*b),
                2**d*(8*a + 12*b))
    return a+b


def representative(n, positions):
    """One increasing tuple of positions represents an orbit of words."""
    t = [0] * (n+1)
    for i in positions:
        t[i] += 1
    return tuple(t)


def representatives(n, r):
    for p in combinations_with_replacement(range(n+1), r):
        if p <= tuple(n-x for x in reversed(p)):
            yield p


def ends(n, r):
    lo = (n//2,) * r
    hi = [(), (0,), (0, n), (0, 0, 1) if n == 1 else (0, 1, n)][r]
    return tuple(bottom(representative(n, p)) for p in (lo, hi))


def decode(k, z):
    if k < 1:
        raise ValueError("k must be positive")
    if k <= 6:
        return next((dict(start=k, bins=b) for b in SHORT[k] if b[0] == z), None)
    n, r = divmod(k-3, 4)
    lo, hi = ends(n, r)
    if lo <= z <= hi:
        for p in representatives(n, r):
            w = representative(n, p)
            if bottom(w) == z:
                return dict(start=k, bins=histogram(w), readings=sorted({w, w[::-1]}))
    return None


def verify(stop):
    data = json.loads(DATA.read_text(encoding="utf-8"))
    histograms = 0
    for row in data["words"]:
        k = row["k"]
        for w, x, y in row["values"]:
            h = histogram(w)
            assert h[0] == bottom(w) and h[-1] == 2*4**(len(w)-1)
            assert sum(i*b for i, b in enumerate(h, k)) == x
            assert sum(i*(i-1)*b for i, b in enumerate(h, k)) == y
            assert h == histogram(w[::-1])
            histograms += 1
    print("Histograms against archived moments:", histograms)
    total = 0
    for n in range(1, stop+1):
        for r in range(4):
            seen = set()
            for p in representatives(n, r):
                w = representative(n, p)
                z = bottom(w)
                assert z == bottom(w[::-1])
                assert z not in seen, (n, r, p)
                seen.add(z)
            assert len(seen) == counts(n, r)[0]
            assert (min(seen), max(seen)) == ends(n, r)
            total += len(seen)
    print("Orders 7 through", 4*stop+6, "distinct coefficients within orders:", total)
    for k, charts in SHORT.items():
        for b in charts:
            assert decode(k, b[0])["bins"] == b
    assert decode(17, 2864256)["readings"] == [(0, 0, 1, 1), (1, 1, 0, 0)]
    assert decode(17, 2864384)["readings"] == [(0, 1, 0, 1), (1, 0, 1, 0)]
    assert decode(17, 2864257) is None
    print("Valid and invalid inputs at k=17: PASS")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--decode", type=int, nargs=2, metavar=("K", "COUNT"))
    p.add_argument("--stop", type=int, default=25)
    args = p.parse_args()
    if args.decode:
        k, z = args.decode
        if k < 1:
            p.error("k must be positive")
        print(json.dumps(decode(k, z), ensure_ascii=False))
    else:
        if args.stop < 1:
            p.error("--stop must be positive")
        verify(args.stop)


if __name__ == "__main__":
    main()
