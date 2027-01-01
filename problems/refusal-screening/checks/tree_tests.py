"""Capped vertex-cover queries on a labelled tree, using the standard library.

Default: rebuild graphs from their edges, enumerate small tests and solve
small decision problems without using the formula as a pruning bound.
Use --output NEW.json to produce two rounds for a given transcript.
Answer 1 if the refused vertices cover every edge and 0 otherwise.
"""
import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import sys


def names(m):
    return (['X', 'Y', 'Z0', 'Z1'] + [f'A{i+1}' for i in range(m)]
            + [f'P{i+1}_{b}' for i in range(m) for b in (0, 1)])


def edges(x, a):
    """A tree with m anchors, two keys, and m pairs of leaves."""
    yield 'Y', 'Z0'
    yield 'Y', 'Z1'
    yield 'X', f'Z{a}'
    for i, b in enumerate(x):
        yield 'X', f'A{i+1}'
        yield 'X', f'P{i+1}_{b}'
        yield 'Y', f'P{i+1}_{1-b}'


def probe(m, i):
    return {'X', 'Z0', 'Z1'} | {f'P{k+1}_{b}' for k in range(m)
                                for b in (0, 1) if (k, b) != (i, 1)}


def gate(m, prefix, key=1):
    return ({'Y', f'Z{key}'} | {f'A{k+1}' for k in range(m)}
            | {f'P{k+1}_{b}' for k in range(m) for b in (0, 1)
               if k >= len(prefix) or b == prefix[k]})


def first(m, j):
    return [probe(m, i) for i in range(j)]


def later(m, w, bits):
    j = len(bits)
    r = max(m-w-j, 0)
    return ([probe(m, i) for i in range(j, m)]
            + [gate(m, bits+tail) for tail in product((0, 1), repeat=r)])


def answer(E, queries):
    return tuple(int(all(u in D or v in D for u, v in E)) for D in queries)


def decode(m, w, bits, more):
    j = len(bits)
    x = bits + more[:m-j]
    k = 0
    for b in x[j:max(j, m-w)]:
        k = 2*k+b
    return x, more[m-j+k]


def construction(m, w, j):
    V = set(names(m))
    cap = 2*m+2+w
    count = m+(1 << max(m-w-j, 0))
    a = first(m, j)
    assert len(a) == j
    for x in product((0, 1), repeat=m):
        for bit in (0, 1):
            E = list(edges(x, bit))
            ans = answer(E, a)
            assert ans == x[:j]
            b = later(m, w, ans)
            assert len(a)+len(b) == count
            assert all(D <= V and len(D) <= cap for D in a+b)
            assert decode(m, w, ans, answer(E, b)) == (x, bit)
    return count


def truth_tables(m):
    """Return the minimum refusal cost for each truth table on the promise."""
    V = {v: i for i, v in enumerate(names(m))}
    n = len(V)
    states = list(product(product((0, 1), repeat=m), (0, 1)))
    state_bits = (1 << len(states))-1
    by_edge = {}
    for s, (x, a) in enumerate(states):
        E = set(edges(x, a))
        assert len(E) == n-1
        seen = {'X'}
        while True:
            next_seen = seen | {w for u, v in E if {u, v} & seen for w in (u, v)}
            if next_seen == seen:
                break
            seen = next_seen
        assert seen == V.keys()
        for u, v in E:
            assert u in {'X', 'Y'} and v not in {'X', 'Y'}
            e = (1 << V[u]) | (1 << V[v])
            by_edge[e] = by_edge.get(e, 0) | (1 << s)
    costs = {}
    for D in range(1 << n):
        uncovered = 0
        for uv, states_with_edge in by_edge.items():
            if not D & uv:
                uncovered |= states_with_edge
        covered = state_bits ^ uncovered
        cost = D.bit_count()
        costs[covered] = min(costs.get(covered, n+1), cost)
    assert min(costs[state_bits], n) == 2
    return states, costs


def masks(states, m, w):
    """All nonempty, nonconstant masks per the face description."""
    pure, mixed = set(), set()
    for face in product((-1, 0, 1), repeat=m):
        indices = [s for s, (x, a) in enumerate(states)
                   if all(b == -1 or b == v for b, v in zip(face, x))]
        M = sum(1 << s for s in indices)
        if face.count(-1) < m:
            pure.add(M)
        if face.count(-1) <= w:
            for a in (0, 1):
                mixed.add(sum(1 << s for s in indices if states[s][1] == a))
    return pure, mixed


def partitions(group, tests):
    cells = [group]
    for mask in tests:
        cells = [v for C in cells for v in (C & mask, C & ~mask) if v]
    return tuple(sorted(cells))


def small_optimum(n, tables, first_size):
    """Exact fixed-list search in each fibre of each first-round list.

    A state pair still in one cell has to be separated by some remaining
    question. Branch on the pair having the fewest choices. Memoization
    keys contain the unresolved cells and the depth, never a graph formula.
    """
    all_states = (1 << n)-1
    tests = sorted({min(a, all_states ^ a) for a in tables} - {0})
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    choices = {p: tuple(q for q in tests if (p & q).bit_count() == 1) for p in pairs}
    pairs.sort(key=lambda p: len(choices[p]))

    @lru_cache(None)
    def possible(cells, depth):
        if not cells:
            return True
        if depth == 0 or any(C.bit_count() > 1 << depth for C in cells):
            return False
        p = next(p for p in pairs if any((C & p) == p for C in cells))
        for q in choices[p]:
            rem = tuple(sorted(v for C in cells for v in (C & q, C & ~q)
                               if v.bit_count() > 1))
            if possible(rem, depth-1):
                return True
        return False

    for total in range((n-1).bit_length(), n):
        for a in combinations(tests, first_size):
            if all(C.bit_count() == 1 or possible((C,), total-first_size)
                   for C in partitions(all_states, a)):
                return total
    raise AssertionError('The small problem is infeasible')



def optimal_lists(m, w, states, tables):
    """Enumerate every optimum list of distinct truth tables for m<=2.
    Compare full collections, with signs and without order.
    """
    H = (1 << len(states))-1
    r = m-w
    n = m+(1 << r)
    good = {tuple(q) for q in combinations(sorted(tables-{0, H}), n)
            if len(partitions(H, q)) == len(states)}
    pure, mixed = masks(states, m, w)
    def half(i, b):
        return sum(1 << k for k, (x, _) in enumerate(states) if x[i] == b)
    def key(c):
        return sum(1 << k for k, (_, a) in enumerate(states) if a == c)
    pairs = [(half(i, 0), half(i, 1)) for i in range(m)]
    faces = {a for a in pure | {H} if a.bit_count() == 2 << w}
    target = set()
    for cover in combinations(sorted(faces), 1 << r):
        if sum(cover) != H:
            continue
        if any(a & b for a, b in combinations(cover, 2)):
            continue
        for p in product(*pairs):
            for choices in product((0, 1), repeat=len(cover)):
                q = [a & key(c) for a, c in zip(cover, choices)]
                assert set(q) <= mixed
                target.add(tuple(sorted(list(p)+q)))
    standard = len(target)
    if r == 1:
        for i in range(m):
            triples = [a & key(c) for a in pairs[i] for c in (0, 1)]
            for p in product(*(pairs[:i]+pairs[i+1:])):
                for q in combinations(triples, 3):
                    target.add(tuple(sorted(p+q)))
    assert good == target
    return standard, len(target)-standard


def audit():
    exact, patterns, profiles = 0, 0, 0
    for m in range(1, 5):
        states, costs = truth_tables(m)
        full = (1 << len(states))-1
        b0 = 2*m+2
        below = [k for k, c in costs.items() if c < b0]
        assert all((q & (3 << i)) in (0, 3 << i) for q in below
                   for i in range(0, len(states), 2))
        for w in range(m+1):
            got = {k for k, c in costs.items() if c <= b0+w}
            pure, mixed = masks(states, m, w)
            assert got == (pure | mixed | {0, full})
            patterns += 1
            if m <= 2:
                print('Optimal fixed lists by type:', m, w, optimal_lists(m, w, states, got))
            row = []
            for j in range(m+1):
                t = construction(m, w, j)
                profiles += 1
                if m <= 3 and j < m:
                    n = small_optimum(len(states), got, j)
                    assert n == t, (m, w, j, n, t)
                    exact += 1
                row.append(t)
            if m <= 3:
                print('Tree m =', m, 'extra =', w, 'costs by first batch:', row)
    print('Refusal sets:', sum(1 << (3*m+4) for m in range(1, 5)),
          '| face families:', patterns, '| schedules:', profiles,
          '| exact searches:', exact)
    print('Tree-cap audit passed.')


def export(path, m, w, digits):
    bits = tuple(int(v) for v in digits)
    j = len(bits)
    r = max(m-w-j, 0)
    data = dict(model='Labelled bipartite tree', m=m, extra=w, cap=2*m+2+w,
                total=m+(1 << r), first_answers=digits,
                names=names(m),
                answer='1 if refused vertices cover every edge. Reset before each query.',
                indexing='A and P indices start at 1. Z indices and binary leaf choices are 0 or 1.',
                rule='Probe replies give the address bits in increasing order. '
                     'Use the remaining address bits specified in each row to read the key.')
    # Stream the long tail to avoid holding a large schedule in memory.
    with path.open('x', encoding='utf8', newline='\n') as out:
        out.write(json.dumps(data, indent=1)[:-1].rstrip())
        for stage in (1, 2):
            out.write(',\n "round_'+str(stage)+'": [')
            sep = ''
            for i in (range(j) if stage == 1 else range(j, m)):
                row = dict(read_address_bit=i+1, refuse=sorted(probe(m, i)))
                out.write(sep+'\n  '+json.dumps(row))
                sep = ','
            if stage == 2:
                for tail in product((0, 1), repeat=r):
                    p = bits+tail
                    row = dict(read_key_if_address_starts=''.join(map(str, p)),
                               refuse=sorted(gate(m, p)))
                    out.write(sep+'\n  '+json.dumps(row))
                    sep = ','
            out.write('\n ]')
        out.write('\n}\n')
    print('Saved', data['total'], 'reset tests to', path)


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise RuntimeError('Use Python 3.10+ with assertions enabled')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--m', type=int)
    ap.add_argument('--extra', type=int, help='additional allowance w above 2m+2')
    ap.add_argument('--answers', help='first batch answers, one digit per test')
    ap.add_argument('--output', type=Path, help='create a new JSON test list')
    args = ap.parse_args()
    if args.output is None:
        if any(v is not None for v in (args.m, args.extra, args.answers)):
            ap.error('Provide --output NEW.json to generate a plan')
        audit()
        return
    m = 10 if args.m is None else args.m
    w = 0 if args.extra is None else args.extra
    digits = '01011'[:m] if args.answers is None else args.answers
    if m < 1 or not 0 <= w <= m or len(digits) > m or set(digits)-{'0', '1'}:
        ap.error('Require m >= 1, 0 <= extra <= m and at most m binary digits.')
    try:
        export(args.output, m, w, digits)
    except OSError as exc:
        ap.error(str(exc))


if __name__ == '__main__':
    main()
