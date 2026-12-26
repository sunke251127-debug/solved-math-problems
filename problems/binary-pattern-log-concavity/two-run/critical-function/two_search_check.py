"""Independent audit for the four small-P full-axis records.

This checks the cutoffs, root brackets, all literal pattern splits at the
finite contacts, and the number of positions in each direction. It does not
replace the polynomial positivity and high-score certificates themselves.
Only the Python standard library is used.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path


ROOT = Path(__file__).resolve().parent / 'verification'
DIRECTIONS = {'I': (1, 1, 0), 'II': (1, 0, 0),
              'III': (0, 0, 0), 'IV': (0, 0, 1)}
GROUPS = ['', '_more', '_seven', '_bridge']


def record(group):
    path = ROOT / ('two_search'+group+'.txt')
    return [v.split() for v in path.read_text(encoding='utf-8-sig').splitlines() if v]


def entries(group):
    active = False
    for fields in record(group):
        if fields[:2] in (['P', 'K-pair'], ['P', 'K'], ['P', 'j']):
            active = True
            continue
        if not active:
            continue
        if not fields[0].isdecimal():
            break
        if group == '':
            p, pair, j, n, l, u = fields
            ks = list(map(int, pair.split(',')))
            k = j
        elif group == '_seven':
            p, j, l, u, _ = fields
            if p == '7':
                ks, k, n = [6], '6', '16'
            else:
                ks, k, n = [int(j)-1, int(j)], j, 'infinity'
        else:
            p, K, j, k, n, l, u = fields
            ks = [int(K)]
        for K in ks:
            yield int(p), K, int(j), int(k), None if n == 'infinity' else int(n), Q(l), Q(u)


def multiply(a, b):
    v = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return v


def add(a, b):
    r = [0]*max(len(a), len(b))
    for arr in (a, b):
        for i, v in enumerate(arr):
            r[i] += v
    return r


def scaled(a, x):
    return [x*t for t in a]


def value(a, z):
    r = Q(0)
    for u in reversed(a):
        r = z*r+u
    return r


def mass(p, j):
    return [comb(j-g, g)*p**(j-2*g) for g in range(j//2+1)]


def d(p, j, z):
    def avg(i):
        a = mass(p, i)
        return value([t*x for t, x in enumerate(a)], z)/value(a, z)
    return p+2+2*(j+1)*avg(j)-j*avg(j-1)-(j+2)*avg(j+1)


@lru_cache(None)
def literal(p, k, n):
    # Extend a word one bit at a time. Retaining at most p+1 final bits
    # is enough to test the next hit of the longer pattern.
    ans = None
    for a in range(1, p+2):
        b = p+2-a
        if p == 1:
            basic, extra = '10', '1'*a+'0'*b
        else:
            basic, extra = '01', '0'*a+'1'*b
        pre = {''}
        for w in (basic, extra):
            pre.update(w[:i] for i in range(1, len(w)))
        transitions = {}
        for s in pre:
            for bit in '01':
                t = s+bit
                e = int(t.endswith(extra))
                states = [w for w in pre if t.endswith(w)]
                transitions[s, bit] = max(states, key=len), int(t.endswith(basic))+e, e
        q = {('', 0, 0): 1}
        for i in range(n):
            new = defaultdict(int)
            for (state, hits, power), count in q.items():
                for bit in ('1' if i == n-1 else '01'):
                    target, u, v = transitions[state, bit]
                    if hits+u <= k+1:
                        new[target, hits+u, power+v] += count
            q = new
        rows = [[0]*(k+2) for _ in range(3)]
        for (_, hits, power), count in q.items():
            if hits >= k-1:
                rows[hits-k+1][power] += count
        for r in rows:
            while r and not r[-1]:
                r.pop()
            assert r
        if ans is None:
            ans = rows
        assert ans == rows, ('different split', p, k, n, a)
    return ans


def verify_endpoint(t):
    p, K, j, k, n, l, u = t
    assert k >= K and j == K+1-K%2 and u-l == Q(1, 10**9)
    C = mass(p, j)
    O = Q(j+1, j+2)*(1-(j+1)*l**j/value(C, l)**2)
    assert O < Q(K+1, K+2)
    if n is None:
        assert p < j == k and d(p, j, l) > 0 > d(p, j, u), t
        return
    assert (p == 1 and j == k) or (p in (5, 6, 7) and n == 2*k+p-3)
    a, b, c = literal(p, k, n)
    D = (k+1)*(j+2)
    num = add(scaled(multiply(C, C), D-j-1), [0]*j+[(j+1)**2])
    f = add(multiply(num, multiply(b, b)), scaled(multiply(multiply(C, C), multiply(a, c)), -D))
    signs = [v > 0 for v in f if v]
    assert signs[0] and not signs[-1] and signs == sorted(signs, reverse=True)
    assert value(f, l) > 0 > value(f, u), t
    if j > p:
        assert d(p, j, u) > 0


def spans(group):
    return {
        '': {1: (4, 140), 2: (2, 104), 3: (4, 110)},
        '_more': {4: (4, 96), 5: (4, 72), 6: (4, 100), 7: (4, 92)},
        '_seven': {p: (6, 74) for p in range(7, 14)},
        '_bridge': {5: (14, 120), 6: (14, 124), 7: (16, 130)},
    }[group]


def retained(group, ts, p, k):
    if group == '_more':
        if k > 19:
            return [None]
        return [v for v in ts if v[1] <= k and v[0] <= p <= (6 if v[0] <= 5 else 7)]
    if group == '_bridge':
        return [next(v for v in ts if v[0] == p and v[1] == min(k, 27))]
    if group == '_seven':
        if k > 23:
            return [None]
        by_j = {}
        for v in ts:
            if v[1] <= k and v[0] <= p:
                if v[2] in by_j:
                    old = by_j[v[2]]
                    assert old[5:] == v[5:] or old[6] < v[5]
                by_j[v[2]] = v
        return list(by_j.values())
    ts = [v for v in ts if v[0] == p and v[1] <= k]
    if k > max(v[1] for v in ts):
        return [None]
    return [v for v in ts if not any(w[1] > v[1] and w[6] >= v[6] for w in ts)]


def count_direction(group, ts, p, direction):
    lo, hi = spans(group)[p]
    e, sh, d0 = DIRECTIONS[direction]
    points = newton = special = extra = 0
    for k in range(lo, hi+1):
        r, s = k+sh, k+d0
        T = p*(r+1)
        right = r+s-e+2
        if group == '':
            T = max(T, 2*s+2)
            if p == 1:
                right = s+1+(r+2-e)//2
                for v in ts:
                    if v[0] == p and v[3] == k and v[4] is not None:
                        T = max(T, v[4]+1)
        tasks = retained(group, ts, p, k)
        assert tasks
        extra += len(tasks)-1
        for v in tasks:
            points += max(0, T-right)
            newton += 2*s+1
            if v is None or (v[0], v[3]) != (p, k):
                continue
            if v[4] is None:
                special += int(direction == 'IV')
            elif direction == ('IV' if p == 1 else 'III'):
                assert right <= v[4] < T
                points -= 1
                special += 1
    return (points, newton, special, extra) if group == '' else (points, newton, special)


def section(group, title):
    lines = record(group)
    pos = lines.index(title.split())+1
    out = []
    while pos < len(lines) and lines[pos][0].isdecimal():
        out.append(tuple(map(int, lines[pos])))
        pos += 1
    return out


def smooth_records():
    def counts(p, r0, h):
        ev = 2*(4*p+9)**2
        small = sum(p*i+2+2*(r0-3) for i in range(1, 2*h))
        blocks = [(p, m, 2*m*(p+2)+2) for m in range(h, 2*h+h%2)]
        return ev, small, blocks

    old = []
    for p, r0, h in [(5, 73, 21), (6, 101, 17), (7, 93, 17)]:
        even, small, blocks = counts(p, r0, h)
        old.append((p, even, small, sum(v[-1] for v in blocks)))
    assert old == section('_more', 'p even short blocks')
    sm, tested = [], []
    for p, h in enumerate((34, 26, 22, 19, 18, 16, 15), 7):
        even, small, blocks = counts(p, 75, h)
        sm.append((p, even, small))
        tested.extend(blocks)
    assert sm == section('_seven', 'p even short')
    assert tested == section('_seven', 'p m absolute and Newton positions')
    regular, direct = [], []
    rates = section('_bridge', 'P cap k0 H B 100*alpha A4+A5 G lower bound (millionths)')
    assert [v[0] for v in rates] == [5, 6, 7]
    for p, cap, k0, h, b, alpha, seeds, floor in rates:
        assert seeds == 13*p+4*k0
        assert 0 <= alpha <= 100 and k0 >= 2*h+2 and b%2 == 0
        w = Q(2*cap, p*(p-1))
        err = (Q(p, 2*(p-1))+1/(4*w))*w**k0/value(mass(1, k0), w)**2
        rate = Q(k0+1, k0+2)*(1-(k0+2)*err)
        assert rate > Q(28, 29) and int(rate*10**6) == floor
        regular.extend([(p, b, 1), (p, b, 2)])
        regular.extend((p, m, 0) for m in range(h, 2*h+h%2))
        for e in (0, 1):
            stop = 2*(h+e*b)
            total = sum((1+(i >= k0-1))*(p*i+2+2*max(k0-1, i)) for i in range(2, stop))
            direct.append((p, e, stop, total))
    assert regular == section('_bridge', 'P block size case')
    assert direct == section('_bridge', 'P mark end individual and Newton checks')
    print('PASS smoothing record sizes and three positive-rate bounds', len(tested), len(regular))


def main():
    smooth_records()
    seen = {}
    finite = set()
    total = [0, 0, 0]
    for group in GROUPS:
        ts = list(entries(group))
        for v in ts:
            verify_endpoint(v)
            assert v[:2] not in seen
            seen[v[:2]] = v
            if v[4] is not None:
                finite.add((v[0], v[3], v[4]))
        lines = {}
        for f in record(group):
            if f[0].isdecimal() and f[1] in DIRECTIONS:
                key = int(f[0]), f[1]
                assert key not in lines
                lines[key] = tuple(map(int, f[2:]))
        assert len(lines) == 4*len(spans(group))
        for p in spans(group):
            for direction in DIRECTIONS:
                v = count_direction(group, ts, p, direction)
                assert lines[p, direction] == v, (group, p, direction, lines[p, direction], v)
                for i in range(3):
                    total[i] += v[i]
        print('PASS', 'two_search'+group, 'cutoffs', len(ts), 'directions', len(lines))
    bands = {1: (4, 35), 2: (2, 21), 3: (4, 15), 4: (4, 19), 5: (4, 27),
             6: (4, 27), 7: (4, 27), 8: (8, 23), 9: (10, 23), 10: (10, 23),
             11: (12, 23), 12: (14, 23), 13: (18, 23)}
    wanted = {(p, k) for p, (a, b) in bands.items() for k in range(a, b+1)}
    assert set(seen) == wanted - {(7, 5), (7, 7)}
    print('PASS distinct cutoffs', len(seen), 'plus legacy (1,2),(1,3)')
    print('PASS distinct finite contacts', len(finite), 'literal splits', sum(p+1 for p, _, _ in finite))
    print('PASS individual, Newton and distinguished counts', *total)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
