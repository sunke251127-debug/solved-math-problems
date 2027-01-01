"""Cap-limited blocking tests on a synthetic three-layer extremizer.

Run without flags for the independent checks. Use --output FILE to create a
new JSON test list. '1' always means that all routes were blocked. Tests reset.
A first transcript can be supplied via --answers to generate the second round.
All computations are deterministic and require only the Python standard library.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys

from forest import family

t, C, K = 6, 37, 40
MUST, OPTIONAL, T, S, Z, SIDE = family(t, C, h=10)
I, X, Y = 'D000', 'X0_0', 'X0_1'
P = Z[I, X] | Z[I, Y]
ORDER = sorted(P)
m = len(Z[I, X])
H = comb(2*m, m)
OWNER = {v: i for i in T for v in S[i]}
EDGES = sorted(OPTIONAL)
N = len(SIDE)


def key(i, j):
    return (i, j) if (i, j) in Z else (j, i)


def incidence(must):
    """Missing edges are represented by their set of indices."""
    routes = EDGES + sorted(must)
    row = dict.fromkeys(SIDE, 0)
    for k, e in enumerate(routes):
        for v in e:
            row[v] |= 1 << k
    full = (1 << len(routes)) - 1

    def missed(D, minimal=False):
        seen = once = 0
        for v in D:
            r = row[v]
            if minimal:
                once = (once & ~r) | (r & ~seen)
            seen |= r
        if minimal:
            assert all(once & row[v] for v in D)
        return full ^ seen
    return missed


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def closed(k):
    return (choose(2058, k-6) + 6*choose(2041, k-22)
            + 6*choose(2024, k-38) + 111*(k == 40))


def cut_checks():
    """Branch on all six distinguished labels, then each exposed contact.
    Two independent counts use minimality witnesses and a generating product.
    """
    missed = incidence(MUST)
    cuts, first = set(), {}
    total = [0]*(K+1)
    for l in range(t+1):
        for omitted in combinations(sorted(T), l):
            A = set(omitted)
            forced = T - A
            for i, j in combinations(omitted, 2):
                if SIDE[i] != SIDE[j]:
                    forced |= Z[key(i, j)]
            contacts = [(i, x) for i in omitted for x in sorted(S[i])]
            if len(forced) + len(contacts) > K:
                continue

            def visit(j, D):
                if len(D) + len(contacts) - j > K:
                    return
                if j == len(contacts):
                    assert missed(D, True) == 0
                    assert frozenset(D) not in cuts
                    cuts.add(frozenset(D))
                    for v in D:
                        first[v] = min(first.get(v, K+1), len(D))
                    return
                i, x = contacts[j]
                visit(j+1, D | {x})
                visit(j+1, D | Z[i, x])
            visit(0, forced)

            # A private contact with j marks contributes x*(1+x)^j + x^j.
            # Every remaining unforced label is a free factor 1+x.
            q = [0]*(K+1)
            q[len(forced)] = 1
            free = N - len(forced) - len(omitted)
            for i, x in contacts:
                j = len(Z[i, x])
                free -= 1+j
                r = [0]*(K+1)
                for a, z in enumerate(q):
                    if not z:
                        continue
                    if a+j <= K:
                        r[a+j] += z
                    for w in range(min(K-a, j+1)):
                        r[a+1+w] += z*comb(j, w)
                q = r
            assert free >= 0
            for a, z in enumerate(q):
                for b in range(a, K+1):
                    if z:
                        total[b] += z*choose(free, b-a)
    assert Counter(map(len, cuts)) == {6: 1, 22: 6, 38: 6, 40: 111}
    assert Counter(first.values()) == {6: 6, 22: 102, 40: 1956}
    assert total == [closed(k) for k in range(K+1)]
    assert total[40] == 116934847342031119216941052195339671278214811317633722210320751183780463567
    p = total[40] / comb(N, 40)
    restores = 40*total[40] - (N-39)*total[39]
    assert 0 < restores <= 40*total[40]
    print('Minimal cuts:', len(cuts), ' | B40:', total[40])
    print(f'Uniform blocking (k=40): {p:.10g} | withdrawal repairs: {restores}/{40*total[40]}')


def build(A):
    """Return the compulsory family when the x-group has members A."""
    assert A <= P and len(A) == m
    res = {e for e in MUST if not P.intersection(e)}
    res.update((I, X if z in A else Y, z) for z in P)
    assert len(res) == len(MUST)
    return res


def probe():
    base = (T - {I}) | (S[I] - {X})
    return [(v, base | (P - {v})) for v in ORDER[:-1]]


def read(bits):
    if len(bits) != 2*m-1 or set(bits) - {'0', '1'}:
        raise ValueError('Supply 37 binary answers, 1 for blocked and 0 for open.')
    A = {v for v, b in zip(ORDER, bits) if b == '0'}
    if len(A) == m-1:
        A.add(ORDER[-1])
    if len(A) != m:
        raise ValueError('The answers are inconsistent with a 19 + 19 partition.')
    return A


def template(e):
    """Return the invariant part of an isolating test and the required group."""
    i = OWNER[e[1]]
    L = set(e)
    assert i in L
    if len(T & L) == 1:
        x, y = sorted(L - {i})
        D = (T - {i}) | (S[i] - L) | Z[i, x] | Z[i, y]
    else:
        j, = (T & L) - {i}
        D = (T - L) | (S[i] - L) | (S[j] - L) | Z[key(i, j)] | Z[i, e[1]]
    g = X if X in L else Y if Y in L else None
    assert len(D) == 58 and not D & L
    assert D & P == (Z[I, g] if g else set())
    return D-P, g


TEMPLATES = [template(e) for e in EDGES]


def optional_tests(plan, A):
    for j, (base, g) in enumerate(TEMPLATES):
        if g is None:
            yield j, base
        elif plan == 'two-round':
            yield j, base | (A if g == X else P-A)
        elif plan == 'fixed-76':
            for v in ORDER[:m+1]:
                yield j, base | (P-{v})
        elif plan == 'fixed-77':
            yield j, base | P
        else:
            raise ValueError(plan)


def first_bits(missed):
    return ''.join('0' if missed(D) else '1' for _, D in probe())


def recover(missed, queries, answers, A):
    """Combine a transcript with its known pool memberships and test list."""
    seen = {}
    for (j, D), bit in zip(queries, answers, strict=True):
        g = TEMPLATES[j][1]
        if g and not (A if g == X else P-A) <= D:
            assert not bit
            continue
        assert not (missed(D) >> len(EDGES))
        present = not bit
        assert seen.setdefault(j, present) == present
    assert len(seen) == len(EDGES)
    return sum(1 << j for j in seen if seen[j])


def observation_checks():
    assert (N, len(MUST), len(EDGES), m) == (2064, 1956, 600, 19)
    assert build(Z[I, X]) == MUST
    assert sum(g is not None for _, g in TEMPLATES) == 20
    assert H-1 == 35345263799
    assert 37+580+20*H == 706905276617
    mask = (1 << len(EDGES))-1
    samples = [0, mask, sum(1 << j for j in range(0, len(EDGES), 3))]
    for A in (Z[I, X], Z[I, Y], set(ORDER[::2]), set(ORDER[:m]), set(ORDER[-m:])):
        missed = incidence(build(A))
        for v, D in probe():
            miss = missed(D)
            assert not (miss & mask) and len(D) == 58
            assert miss.bit_count() == (v in A)
        G = read(first_bits(missed))
        assert G == A
        for plan, size, cap in [('two-round', 637, 58), ('fixed-76', 1017, 76),
                                ('fixed-77', 637, 77)]:
            tests = list(optional_tests(plan, G))
            assert size == len(tests) + len(probe())
            assert max(len(D) for j, D in tests) == cap
            if plan != 'two-round':
                assert tests == list(optional_tests(plan, P-G))
            responses = []
            for j, D in tests:
                miss = missed(D)
                assert (miss & mask) == 1 << j
                g = TEMPLATES[j][1]
                required = (A if g == X else P-A) if g else set()
                assert (miss >> len(EDGES)).bit_count() == len(required-D)
                responses.append(miss)
            for optional in samples:
                bits = [not ((r >> len(EDGES)) or (r & optional)) for r in responses]
                assert recover(missed, tests, bits, G) == optional
    print('Blocking tests passed: 37 + 600 = 637. Fixed at 58, 76, 77:',
          37+580+20*H, 1017, 637)


def balanced_game(r, d):
    """Independent minimax audit. Include both orientations and all test sizes."""
    G = list(map(set, combinations(range(2*r), r)))
    tests = set()
    for j in range(d, r+1):
        for a in combinations(range(2*r), j):
            B = set(a)
            for yes in (lambda M: B <= M, lambda M: not (B & M)):
                tests.add(sum(1 << k for k, M in enumerate(G) if yes(M)))
    full = (1 << len(G))-1

    @lru_cache(None)
    def feasible(U, depth):
        n = U.bit_count()
        if n <= 1:
            return True
        if n > (1 << depth):
            return False
        parts = {U & A for A in tests}
        parts.discard(0)
        parts.discard(U)
        for v in sorted(parts, key=lambda a: abs(n-2*a.bit_count())):
            w = U ^ v
            if max(v.bit_count(), w.bit_count()) > (1 << (depth-1)):
                continue
            if feasible(w, depth-1) and feasible(v, depth-1):
                return True
        return False

    if d == r:
        assert all(q.bit_count() == 1 for q in tests) and len(tests) == len(G)
        return len(G)-1
    return next(h for h in range((len(G)-1).bit_length(), len(G))
                if feasible(full, h))


def cover_search(n, k, r):
    target = list(map(set, combinations(range(n), r)))
    masks = [sum(1 << i for i, M in enumerate(target) if M <= set(A))
             for A in combinations(range(n), k)]
    if k == r:
        assert all(x.bit_count() == 1 for x in masks)
        return len(masks)
    full = (1 << len(target))-1
    for j in range(1, len(masks)+1):
        for family_masks in combinations(masks, j):
            state = 0
            for s in family_masks:
                state |= s
            if state == full:
                return j
    raise AssertionError('missing covering')


def small_checks():
    for r in (1, 2, 3):
        q = [balanced_game(r, d) for d in range(1, r+1)]
        c = [cover_search(2*r, k, r) for k in range(r, 2*r+1)]
        assert q[0] == 2*r-1 and q[-1] == comb(2*r, r)-1
        assert c[0] == comb(2*r, r) and c[-2:] == [r+1, 1]
        print('m =', r, 'adaptive tests by d:', q, 'covering numbers by c:', c)


def export(path, plan, answers):
    a = Z[I, X]
    data = dict(model='Synthetic three-layer extremizer', plan=plan,
                answer='1 = all routes blocked, 0 = some route survives. Reset after every test.',
                cap={'fixed-76': 76, 'fixed-77': 77}.get(plan, 58),
                owner=I, neighbours=[X, Y], pool=ORDER,
                rule='For a pool probe, 0 assigns its label to X0_0. Complete the two groups to 19 each.',
                probes=[dict(label=v, refuse=sorted(D)) for v, D in probe()])
    if plan == 'two-round':
        data['source'] = 'supplied answers' if answers else 'synthetic example'
        data['answers'] = answers if answers else first_bits(incidence(MUST))
        a = read(data['answers'])
        data['first_group'] = sorted(a)
    if plan != 'round-one':
        data['decode'] = ('For each target, use a test including the entire required group, if any. '
                          'Read 0 as present and 1 as absent. Skip the other tests for that target.')
        data['route_tests'] = [
            dict(target=EDGES[j], required_group=TEMPLATES[j][1], refuse=sorted(D))
            for j, D in optional_tests(plan, a)]
    data['tests'] = len(data['probes']) + len(data.get('route_tests', []))
    with path.open('x', encoding='utf8', newline='\n') as f:
        json.dump(data, f, ensure_ascii=False, indent=1)
        f.write('\n')
    print('Wrote', data['tests'], 'reset tests to', path)


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise RuntimeError('Use Python 3.10+ with assertions enabled')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, help='a new file, never overwritten')
    ap.add_argument('--plan', choices=['round-one', 'two-round', 'fixed-76', 'fixed-77'])
    ap.add_argument('--answers', help='37 binary answers for a two-round replay')
    args = ap.parse_args()
    if args.output:
        if args.answers is not None and (args.plan not in (None, 'two-round') or not args.answers):
            ap.error('Answers require the two-round plan and 37 binary digits.')
        try:
            export(args.output, args.plan or 'two-round', args.answers)
        except (ValueError, OSError) as exc:
            ap.error(str(exc))
    elif args.answers is not None or args.plan:
        ap.error('Choose a new --output file to save the tests.')
    else:
        cut_checks()
        observation_checks()
        small_checks()
        print('Observation audit passed.')


if __name__ == '__main__':
    main()
