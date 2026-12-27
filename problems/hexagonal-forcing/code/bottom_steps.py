"""Independent integer check of the nearest attainable bottom counts.

No Lean imports, floating point arithmetic or graph enumeration. Inputs from
bottom_counts are computed by exact evaluation of the natural-number transfer.
"""
import argparse
import json
from bottom_counts import SHORT, bottom, histogram, representative, representatives


def target(k):
    if k < 15:
        return {4: 34, 9: 72, 10: 216, 12: 224, 13: 480, 14: 448}.get(k, 0)
    n, r = divmod(k-3, 4)
    return 4**(n-1) * 2**r * ((0, 252, 2, 3) if n % 2 else (0, 28, 12, 4))[r]


def candidates(n, r):
    if r == 0:
        return []
    a = (n-1)//2
    if r == 1:
        return [((n//2,), (n//2-1,))]
    if r == 2:
        return [((0, a), (0, a+1))]
    pairs = [((0, 0, a), (0, 0, a+1))]
    if n % 2:
        pairs.append(((0, a, a), (0, a+1, a+1)))
    return pairs


def check(k):
    if k < 7:
        table = [p[0] for p in SHORT[k]]
    else:
        n, r = divmod(k-3, 4)
        table = [bottom(representative(n, p)) for p in representatives(n, r)]
    table.sort()
    d = target(k)
    if d == 0:
        assert len(table) == 1
        return 0, []
    gaps = [(v-u, (u, v)) for u, v in zip(table, table[1:])]
    assert min(gaps)[0] == d, (k, min(gaps), d)
    pairs = [pair for delta, pair in gaps if delta == d]
    assert len(pairs) == 1 + (k >= 18 and k % 8 == 2)
    if k >= 15:
        exact = [tuple(sorted(bottom(representative(n, p)) for p in pair))
                 for pair in candidates(n, r)]
        assert pairs == sorted(exact), (k, pairs, exact)
    return d, pairs


def within(k, observation, radius):
    if min(k, observation, radius) < 0 or k == 0:
        raise ValueError("k must be positive, count and radius nonnegative")
    gap = target(k)
    found = []
    if k < 7:
        for h in SHORT[k]:
            if abs(h[0]-observation) <= radius:
                found.append({"bins": h})
    else:
        n, r = divmod(k-3, 4)
        for p in representatives(n, r):
            w = representative(n, p)
            if abs(bottom(w)-observation) <= radius:
                found.append({"bins": histogram(w), "readings": sorted({w, w[::-1]})})
    return dict(start=k, observation=observation, radius=radius, least_gap=gap or None,
                uniform_recovery=(gap == 0 or 2*radius < gap),
                matches=sorted(found, key=lambda t: t["bins"][0]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--through", type=int, default=106)
    p.add_argument("--show", type=int, default=22)
    p.add_argument("--within", nargs=3, metavar=("K", "COUNT", "RADIUS"), type=int)
    args = p.parse_args()
    if args.within is not None:
        try:
            print(json.dumps(within(*args.within)))
        except ValueError as exc:
            p.error(str(exc))
        return
    assert not within(17, 2864320, 63)["matches"]
    assert len(within(17, 2864320, 64)["matches"]) == 2
    assert within(17, 2864319, 63)["matches"][0]["bins"][0] == 2864256
    assert within(8, 0, 2000)["uniform_recovery"]
    if args.through < 1:
        p.error("--through must be positive")
    print(" k   least positive distance    closest pairs")
    count = 0
    for k in range(1, args.through+1):
        d, pairs = check(k)
        count += len(pairs)
        if k <= args.show:
            print(f"{k:2}  {d if d else '-':>18}      {pairs}")
    print("Checked all orders through", args.through, "and all", count, "minimizing pairs")


if __name__ == "__main__":
    main()
