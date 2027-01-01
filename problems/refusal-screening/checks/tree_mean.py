"""Uniform-input check for the two-round tree note.

From the actual trees generate all query truth tables. Enumerate first
batches up to answer reversal. Compute the exact minimum independent final
batch in each nonempty cell, with no graph formula in the search.
Also solve a relaxation for a compulsory early test, and run one legal
schedule on every labelled tree in the 34-vertex example.
"""
from functools import lru_cache
from itertools import combinations
from math import comb
import sys
from tree_tests import truth_tables, partitions


def search(m, w, states, costs):
    n = len(states)
    all_states = (1 << n) - 1
    masks = {min(t, all_states ^ t) for t, b in costs.items() if b <= 2*m+2+w}
    tests = sorted(masks - {0})
    pairs = [(1 << x) | (1 << y) for x, y in combinations(range(n), 2)]
    split = {e: [t for t in tests if (e & t).bit_count() == 1] for e in pairs}
    pairs.sort(key=lambda p: len(split[p]))

    @lru_cache(None)
    def feasible(cells, d):
        if not cells:
            return True
        if d <= 0 or any(t.bit_count() > (1 << d) for t in cells):
            return False
        pair = next(e for e in pairs if any(e & t == e for t in cells))
        for q in split[pair]:
            small = tuple(sorted(u for t in cells for u in (t & q, t & ~q)
                                 if u.bit_count() > 1))
            if feasible(small, d-1):
                return True
        return False

    @lru_cache(None)
    def price(cell):
        bits = cell.bit_count()
        if bits <= 1:
            return 0
        for d in range((bits-1).bit_length(), bits):
            if feasible((cell,), d):
                return d
        raise AssertionError('No separating test')

    coordinates = {min(y, all_states ^ y)
                   for i in range(m+1)
                   for y in [sum(1 << k for k,(x,a) in enumerate(states)
                                 if (x+(a,))[i])]}
    eligible = coordinates & masks
    assert len(eligible) == m + int(w >= m)
    sensitive = {t for t in tests if any(
        ((t >> i) & 3) in (1, 2) for i in range(0, n, 2))}
    seen = good = 0
    for j in range(m+1):
        best = n*n+n*m
        winners = set()
        forced = worst = n*n+n*m
        early = set()
        for A in combinations(tests, j):
            seen += 1
            left = partitions(all_states, A)
            score = j*n + sum(p.bit_count()*price(p) for p in left)
            if w == 0 and sensitive.intersection(A):
                worst = min(worst, j+max(price(p) for p in left))
                if score < forced:
                    forced, early = score, set()
                if score == forced:
                    early.add(A)
            if score < best:
                best, winners = score, set()
            if score == best:
                winners.add(A)
        expected = set(combinations(sorted(eligible), j))
        assert best == n*(m+2**max(0, m-w-j))
        assert winners == expected
        good += len(winners)
        if w == 0 and j > 0:
            d = m-j+1
            M = 1 << d
            assert forced == n*(m+1+M)-(3*M+d-1)
            assert worst == m+1+M-int(j == 1)
            assert all(len(sensitive.intersection(A)) == 1 and
                       set(A) <= eligible | sensitive for A in early)
            assert len(early) == n * comb(m, j-1)
            print('Forced m,j =', m, j, '| sum', forced, 'over', n,
                  '| worst', worst, '| equal first lists', len(early))
    assert seen == sum(comb(len(tests), j) for j in range(m+1))
    print('m,w =', m, w, '| first lists', seen, '| attaining', good,
          '| distinct cells', price.cache_info().currsize)
    return seen, good, price.cache_info().currsize



def relaxed_optimum(addresses, groups, marks):
    """Lower bounds by assigning marked states to arbitrary address cells.

    An early positive answer identifies one state. In a cell of s addresses,
    h different states were tested early and b addresses lost both states.
    There remain s-h+b pairs and s-b nonempty addresses. We allow arbitrary
    placement, ignoring which address cells a legal batch actually yields.
    Optimize total cost and maximum cost separately.
    """
    from functools import cache

    @cache
    def lower(s, h):
        least = 3 * addresses
        for b in range(max(0, h-s), h//2+1):
            pairs = s-h+b
            left = s-b
            least = min(least, pairs+max(0, left-1).bit_length())
        return least

    prev = {(0, 0): (0, 0)}
    for i in range(groups):
        best = {}
        for (a, b), (summed, peak) in prev.items():
            ss = range(addresses-a+1) if i+1 < groups else (addresses-a,)
            for s in ss:
                for h in range(min(2*s, marks-b)+1):
                    need = lower(s, h)
                    key = (a+s, b+h)
                    x, y = best.get(key, (10*addresses**2, 10*addresses))
                    best[key] = (min(x, summed+(2*s-h)*need),
                                 min(y, max(peak, need)))
        prev = best
    # Repetitions only discard information. Allow fewer distinct hits as well.
    return tuple(map(min, zip(*(v for (a, b), v in prev.items()
                               if a == addresses and 1 <= b <= marks))))


def forced_bounds():
    totals = 0
    for m in range(1, 7):
        a = 1 << m
        for j in range(1, m+1):
            n = m-j+1
            M = 1 << n
            for k in range(1, j+1):
                score, peak = relaxed_optimum(a, 1 << (j-k), k)
                if k == 1:
                    assert score == 2*a*(n+M)-(3*M+n-1)
                    assert peak == n+M-int(j == 1)
                else:
                    assert score >= 2*a*(n+M)
                    assert peak >= n+M
                totals += 1
    print('Relaxed first-round allocation problems:', totals)


def example():
    """Check all labelled trees for the forced 34-vertex schedule."""
    from collections import Counter
    from itertools import product
    from tree_tests import edges, answer, probe, gate, names
    m = 10
    V = set(names(m))
    special = (0,)*m
    initial = [probe(m, i) for i in range(4)] + [gate(m, special)]
    assert len(V) == 34 and all(D <= V and len(D) <= 22 for D in initial)

    @lru_cache(None)
    def final(replies):
        prefix = replies[:4]
        if replies[-1]:
            return []
        questions = [probe(m, i) for i in range(4, m)]
        questions.extend(gate(m, prefix + tail)
                         for tail in product((0, 1), repeat=m-4)
                         if prefix + tail != special)
        assert all(D <= V and len(D) <= 22 for D in questions)
        return questions

    histories = set()
    counts = Counter()
    for x, a in product(product((0, 1), repeat=m), (0, 1)):
        E = tuple(edges(x, a))
        u = answer(E, initial)
        v = answer(E, final(u))
        assert (u, v) not in histories
        histories.add((u, v))
        counts[len(u)+len(v)] += 1
    assert len(histories) == 2048 and counts == {5: 1, 74: 127, 75: 1920}
    total = sum(k*v for k,v in counts.items())
    assert total == 153403
    print('Forced tree schedule:', sorted(counts.items()), 'sum', total)


if __name__ == '__main__':
    if not __debug__ or sys.version_info < (3, 10):
        raise RuntimeError('Use Python 3.10+ with assertions enabled')
    total = []
    for m in range(1, 4):
        states, costs = truth_tables(m)
        for w in range(m+1):
            total.append(search(m, w, states, costs))
    print('Total first lists, optimal first lists, cells:', *map(sum, zip(*total)))
    forced_bounds()
    example()
    print('Uniform-mean audit passed.')
