"""Check the word <-> (path matching, subset) bijection in both directions.

Only the Python 3 standard library is needed. A matching is represented by
the increasing tuple of left endpoints of its edges, with vertices from 1.
"""

from itertools import combinations, groupby, product
from math import comb


def encode(word):
    """Return (score, matching, subset) for a binary word ending in 1."""
    if not word or word[-1] != "1" or set(word) - {"0", "1"}:
        raise ValueError("expected a binary word ending in 1")
    runs = [len(list(group)) for _, group in groupby(word)]
    initial = int(word[0])
    tiles = [1 + initial]
    extras = [runs[0] - 1] if initial else []
    for i in range(initial, len(runs), 2):
        zeros, ones = runs[i:i+2]
        extras.append(zeros - 1)
        tiles.append(1 if ones == 1 else 2)
        if ones >= 2:
            extras.append(ones - 2)
    edges, bars = [], []
    pos = 1
    for length in tiles:
        if length == 2:
            edges.append(pos)
        pos += length
    cursor = 0
    for extra in extras[:-1]:
        cursor += extra + 1
        bars.append(cursor)
    return sum(tiles) - 2, tuple(edges), tuple(bars)


def decode(n, k, edges, bars):
    """Recover a word from the two finite sets. Reject invalid encodings."""
    edges, bars = tuple(edges), tuple(bars)
    if n < 1 or k < 0 or any(i < 1 or i > k+1 for i in edges):
        raise ValueError("invalid length, score or edge")
    if any(i + 1 >= j for i, j in zip(edges, edges[1:])):
        raise ValueError("edges must be disjoint and in increasing order")
    m = k + 2 - len(edges)
    cuts = (0, *bars, n-m+1)
    if len(bars) != k or any(x >= y for x, y in zip(cuts, cuts[1:])):
        raise ValueError("expected a k-subset of [n-m] in increasing order")
    extras = iter(y-x-1 for x, y in zip(cuts, cuts[1:]))
    starts = set(edges)
    pieces = []
    pos = 1
    while pos <= k+2:
        paired = pos in starts
        if pos == 1:
            if paired:
                pieces.append("1" * (1 + next(extras)))
        else:
            pieces.append("0" * (1 + next(extras)))
            pieces.append("1" * (2 + next(extras)) if paired else "1")
        pos += 1 + paired
    return "".join(pieces)


def matchings(vertices, start=1):
    """Branch on the first vertex not yet considered."""
    if start > vertices:
        yield ()
        return
    yield from matchings(vertices, start+1)
    if start < vertices:
        for rest in matchings(vertices, start+2):
            yield (start, *rest)


def check(limit=14):
    if not __debug__:
        raise RuntimeError("use Python without -O")
    assert encode("110001011") == (3, (1, 4), (2, 5, 6))
    total = 0
    for n in range(1, limit+1):
        counts = [0] * (n+1)
        for prefix in product("01", repeat=n-1):
            word = "".join(prefix) + "1"
            k, edges, bars = encode(word)
            assert k == sum(word.startswith(p, i) for i in range(n) for p in ("10", "011"))
            assert decode(n, k, edges, bars) == word
            counts[k] += 1
        for k, count in enumerate(counts):
            assert bool(count) == (3*k+2 <= 2*n)
            if not count:
                continue
            actual = 0
            for edges in matchings(k+2):
                m = k+2-len(edges)
                # With k=0, combinations([], 0) would also accept a negative budget.
                if n-m < k:
                    continue
                for bars in combinations(range(1, n-m+1), k):
                    word = decode(n, k, edges, bars)
                    assert len(word) == n and encode(word) == (k, edges, bars)
                    actual += 1
            expected = sum(comb(m, k+2-m)*comb(n-m, k)
                           for m in range((k+3)//2, min(k+2, n-k)+1))
            assert count == expected == actual
            total += actual
    assert total == 2**limit-1
    print(f"Path matching bijection: {total:,} words and {total:,} pairs through n={limit}.")


if __name__ == "__main__":
    check()
