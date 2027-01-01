"""Section 9. Six rows and arbitrarily many columns.

All branches describe intervals of integer multiplicities. A free coordinate
can grow without limit. The cutoff restricts branching, never the theorem.
Uses Python 3.10+ with the standard library and assertions enabled.
"""
from collections import Counter
from itertools import combinations, permutations
import sys

N = 6
T = range(N)


def families():
    """One representative per row orbit, built by successive stabilizers."""
    layers = []
    for k in (3, 2, 4, 1, 5):
        options = [()]
        for v in range(1, 1 << N):
            if v.bit_count() == k:
                extra = [a + (v,) for a in options
                         if all((u ^ v).bit_count() != 2 for u in a)]
                options.extend(extra)
        layers.append(options)
    group = [tuple(sum(1 << p[i] for i in T if v >> i & 1)
                   for v in range(1 << N)) for p in permutations(T)]

    assert [len(s) for s in layers] == [271, 76, 76, 7, 7]
    labelled = 0

    def grow(step, prefix, stabilizer):
        nonlocal labelled
        if step == len(layers):
            assert len(group) % len(stabilizer) == 0
            labelled += len(group) // len(stabilizer)
            if prefix:
                yield prefix
            return
        seen = set()
        for a in layers[step]:
            if a in seen:
                continue
            subgroup = []
            for p in stabilizer:
                image = tuple(sorted(p[v] for v in a))
                seen.add(image)
                if image == a:
                    subgroup.append(p)
            assert subgroup
            yield from grow(step + 1, prefix + a, subgroup)

    yield from grow(0, (), group)
    assert labelled == 76_699_504  # including the empty family


def terms(B, H):
    """Hall deficiencies. Merge subsets having the same set of neighbours."""
    for j, col in enumerate(B):
        outside = [x for x in T if not col >> x & 1]
        if len(outside) < 2:
            continue
        for i in T:
            if not col >> i & 1:
                continue
            neighbours = [H[x] & ~H[i] for x in outside if H[x] & ~H[i]]
            candidates = {}
            for k in range(2, len(neighbours) + 1):
                for chosen in combinations(neighbours, k):
                    union = 0
                    for v in chosen:
                        union |= v
                    if union.bit_count() < k:
                        candidates[union] = k
            if candidates:
                yield j, tuple(candidates.items())


def saving(H, w, free, bits):
    """Move cells only between rows growing by identical amounts."""
    classes = {}
    for row in H:
        classes.setdefault(row & free, []).append(sum(w[j] for j in bits[row]))
    width = sum(w)
    total = 0
    for group in classes.values():
        if len(group) < 3:
            continue
        z = sorted(group, reverse=True)
        while True:
            gain, i, x = max(((2 * (x-i-1 + z[x]-z[i]), i, x)
                              for i, x in combinations(range(len(z)), 2)
                              if z[i] < width and z[x]), default=(0, 0, 0))
            if gain <= 0:
                break
            total += gain
            z[i] += 1
            z[x] -= 1
    return total


def check(B, stats, bits):
    m = len(B)
    H = tuple(sum(1 << j for j, c in enumerate(B) if c >> i & 1) for i in T)
    formula = tuple(terms(B, H))
    if not formula:
        stats["no deficiency"] += 1
        return
    pairs = [(a & ~b, b & ~a) for a, b in combinations(H, 2)
             if a & ~b and b & ~a]
    w = [1] * m

    def cover(free):
        # Write each multiplicity as w[j] plus a nonnegative integer
        # if it is free, or w[j] with no change otherwise.
        slope = [0] * m
        urgent = [0] * m
        for j, tests in formula:
            value, cause = 0, 0
            for U, k in tests:
                excess = k - sum(w[t] for t in bits[U])
                if excess > value:
                    value, cause = excess, U & free
            if value:
                slope[j] += value
                for t in bits[cause]:
                    urgent[t] += w[j]
        if not any(slope):
            stats["no deficiency"] += 1
            return
        base = sum(c * b for c, b in zip(slope, w))
        potential = [0] * m
        for U, V in pairs:
            u = sum(w[j] for j in bits[U])
            v = sum(w[j] for j in bits[V])
            if u == v == 1 and not (U | V) & free:
                stats["exchange"] += 1
                return
            if u < v or (u == v and not U & free):
                U, V, u, v = V, U, v, u
            if not V & free:
                # The signed difference is nonnegative throughout this box.
                base -= u-v
                for j in bits[U & free]:
                    slope[j] -= 1
            else:
                for j in bits[V & free]:
                    potential[j] += u-v
        if all(slope[j] <= 0 for j in bits[free]):
            if base <= 0:
                stats["row bound"] += 1
                return
            if base <= saving(H, w, free, bits):
                stats["transfer"] += 1
                return

        # This choice only affects speed. Every split keeps both cases.
        J = [j for j in bits[free] if w[j] < N-1]
        assert J, (B, w, free, base, slope)
        j = max(J, key=lambda v: (urgent[v], potential[v], slope[v]))
        stats["splits"] += 1
        cover(free ^ (1 << j))
        w[j] += 1
        cover(free)
        w[j] -= 1

    cover((1 << m) - 1)


def run():
    bits = [tuple(i for i in range(12) if mask >> i & 1) for mask in range(1 << 12)]
    groups, stats = Counter(), Counter()
    for B in families():
        assert 1 <= len(B) <= 12
        groups[len(B)] += 1
        check(B, stats, bits)
    count = sum(groups.values())
    assert count == 114_111
    assert stats == dict(exchange=40_931, transfer=3_359, splits=488_789,
                         **{"row bound": 400_173, "no deficiency": 158_437})
    assert sum(stats.values()) == count + 2 * stats['splits']
    print('families by number of column types', sorted(groups.items()))
    print('six rows', count, 'families', sum(stats.values()), 'nodes')
    print('branches', sorted(stats.items()))
    print('Six rows, arbitrary width passed.')


if __name__ == '__main__':
    if not __debug__ or sys.version_info < (3, 10):
        raise RuntimeError('Use Python 3.10+ without -O')
    run()
