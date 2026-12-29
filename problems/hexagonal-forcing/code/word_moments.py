"""Cross-check the integer reconstruction and the multiplicity formulas.

The archived values come from the charge transfer and physical examples.
This program uses only the two recurrences and unordered pairs of positions.
No graph library, solver, or numerical approximation is required.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from pathlib import Path
from math import comb
import json

DATA = Path(__file__).resolve().parents[1] / "data" / "joint_chain.json"


def counts(n, r):
    p, c = divmod(n + 1, 2)
    d = p + c
    pal = [1, c, d, c * (p + 1)][r]
    spectra = (comb(n + r, r) + pal) // 2
    means = [1, d, comb(d + 1, 2) + p, comb(d + 2, 3) + d * p][r]
    four = comb(p, 3) if r == 3 else 0
    two = spectra - means - 3 * four
    return spectra, means, Counter({1: means - two - four, 2: two, 4: four})


def words(n, r):
    for occupied in combinations_with_replacement(range(n + 1), r):
        v = [0] * (n + 1)
        for i in occupied:
            v[i] += 1
        if v <= v[::-1]:
            yield tuple(v)


def arrays(n):
    a, b = [1, 29], [0, 1]
    for _ in range(1, n):
        for t in (a, b):
            t.append(26 * t[-1] - t[-2])
    return a, b


def scores(word, a, b):
    n = len(word) - 1
    terms = [(i, (0, 4, 6, 7)[d]) for i, d in enumerate(word) if d]
    first = sum(w * a[i] * a[n-i] for i, w in terms)
    second = sum(w * v * a[i] * b[j-i] * a[n-j]
                 for i, w in terms for j, v in terms if i < j)
    folded = tuple((min(x, y), max(x, y)) for x, y in
                   zip(word[:n//2+1], reversed(word)))
    return first, second, folded


def verify(k, raw=None):
    n, r = divmod(k - 3, 4)
    a, b = arrays(n)
    moments = {tuple(w): (u, v) for w, u, v in raw} if raw else {}
    keys, by_low, by_fold = set(), defaultdict(set), {}
    const1, const2 = set(), defaultdict(set)
    for w in words(n, r):
        u, v, t = scores(w, a, b)
        assert (u, v) not in keys and by_fold.setdefault(t, u) == u
        keys.add((u, v))
        by_low[u].add(t)
        if raw:
            x, y = moments.pop(w)
            const1.add(x + (u << (k-3)))
            const2[u].add(y - (v << (k-3)))
    assert len(const1) <= 1 and all(len(s) == 1 for s in const2.values())
    assert not moments and len(by_fold) == len(by_low)
    assert all(len(ts) == 1 for ts in by_low.values())
    classes = Counter(u for u, _ in keys)
    for u, (t,) in ((u, tuple(ts)) for u, ts in by_low.items()):
        assert classes[u] == 2**max(0, sum(x != y for x, y in t) - 1)
    assert (len(keys), len(by_low), Counter(classes.values())) == counts(n, r)
    assert max(classes.values()) == 2**max(0, min(r, (n+1)//2) - 1)
    gaps = []
    ordered = sorted(keys)
    for (u, v), (x, y) in zip(ordered, ordered[1:]):
        if u == x:
            gaps.append(y - v)
    if n >= 3 and r >= 2:
        expected = 416 if not n % 2 else 24 if r == 3 else 16
        assert min(gaps) == expected
    else:
        assert not gaps
    return len(keys), len(by_low)


def main():
    data = json.loads(DATA.read_text(encoding="utf-8"))
    short = long_count = 0
    for row in data["words"]:
        got = verify(row["k"], row["values"])
        assert got == (row["spectra"], row["first_moments"])
        short += got[0]
    for k, spectra in data["long"]:
        got, _ = verify(k)
        assert got == spectra
        long_count += got
    print("Exact moment differences and reflection classes:", short)
    print("Additional integer score pairs checked:", long_count)
    print("k   spectra  means  fibres of size 1, 2, 4")
    for k in range(7, 31):
        total, means, hist = counts(*divmod(k-3, 4))
        print(f"{k:2} {total:8} {means:6}  {hist[1]:4} {hist[2]:4} {hist[4]:4}")


if __name__ == "__main__":
    main()
