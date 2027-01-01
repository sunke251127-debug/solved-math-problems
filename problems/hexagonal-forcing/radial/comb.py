"""Finite certificates and whole-board spot checks for the branched five-arm family.

Run from radial/ with Python 3.11+.  No packages or external services required.
A list of (left,right) lengths describes one arm, in root-to-tip order.
The first entry belongs to the head. Only repeated units carry side branches.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'code'))
from five_arms import (A, S, V, G, Poset, action, block, closed, common, count,
                       finite, form, phi, plus, shapes, states, valid, vec)
from split38 import polynomial, readings

LOW = ((9, -7), 3, True)
HIGH = ((10, -3), 1, False)
SIDES = [LOW, HIGH]
ZERO = (0, 0)


def offset(X, v, i):
    return frozenset((x+i*v[0], y+i*v[1]) for x, y in X)


def sq(p):
    x, y = p
    return x*x+x*y+y*y


def check_local():
    assert len(finite()['local']) == 7
    P = Poset(S)
    root = block(P, (1, 0))
    out = {block(P, V)}
    for g in SIDES:
        B = action(S, g)
        Q = Poset(B)
        assert valid(S | B) and not S & B
        assert S & closed(B) == {g[0]} and B & closed(S) == {phi((1, 0), g)}
        I = set(P.g) & set(Q.g)
        assert len(I) == 2
        x, y = common(P, Q, I)
        assert x == block(P, g[0]) and y == block(Q, phi((1, 0), g))
        assert P.inter[x] == action({ZERO, (0, -1)}, g)
        out.add(x)
    assert len(out) == 3 and root not in out
    assert P.touch[root] <= P.other[0] and len(P.other[0]) == 5
    assert all(P.touch[o] and P.touch[o] <= P.other[1] for o in out)
    assert len(P.other[1]) == 10
    assert sum(1 for _ in states(P)) == 1392
    assert count(P, {root}, out) == 4
    assert [vec(g) for g in SIDES] == [(6, -12), (6, 6)]
    pieces = [S, *(action(S, g) for g in SIDES)]
    linear = [(2, 1), (1, -1), (1, 2)]
    ranges = [[(min(form(p, f) for p in X), max(form(p, f) for p in X))
               for X in pieces] for f in linear]
    assert ranges == [[(2, 18), (5, 16), (16, 36)],
                      [(-1, 19), (15, 35), (7, 18)],
                      [(-5, 6), (-23, -7), (6, 22)]]
    assert [form(f, V) for f in linear] == [18, 18, 0]
    assert form(linear[0], vec(LOW)) == form(linear[1], vec(HIGH)) == 0
    assert [form(linear[2], vec(g)) for g in SIDES] == [-18, 18]
    assert all(max(abs(a), abs(b), abs(a-b)) <= 2 for a, b in linear)
    assert max(map(sq, A)) <= 17**2 and max(sq(g[0]) for g in G) <= 17**2
    assert all(max(map(sq, X)) <= 19**2 for X in pieces)
    assert all(sq(vec(g)) == 108 for g in G+SIDES)
    assert all(sq(plus(vec(g), vec(h))) <= 324 for g, h in combinations(G, 2))
    return dict(states=1392, minimum=4, ranges=ranges, frames=SIDES)


def straight(n):
    return (ZERO,)*n


def mass(arm):
    return len(arm)+sum(a+b for a, b in arm)


def sizes(arms):
    q = Counter()
    for arm in arms:
        m = 0
        for left, right in reversed(arm):
            q.update(range(1, left+1))
            q.update(range(1, right+1))
            m += 1+left+right
            q[m] += 1
    return q


def draw(arms):
    cells = A
    for g, arm in zip(G, arms, strict=True):
        assert arm[0] == ZERO
        for i, teeth in enumerate(arm[1:]):
            for B in [S]+[offset(action(S, f), vec(f), j)
                          for f, n in zip(SIDES, teeth, strict=True)
                          for j in range(n)]:
                patch = action(offset(B, V, i), g)
                assert not cells & patch
                assert len(cells & closed(patch)) == len(patch & closed(cells)) == 1
                cells = cells | patch
    assert valid(cells)
    return cells


def predict(arms, x, y, z):
    lengths = tuple(map(mass, arms))
    assert lengths in shapes(x, y, z)
    N = sum(lengths)
    h = 35*N+14
    q = sizes(arms)
    assert sum(q.values()) == N
    T = Counter({2: 6*N+6})
    for j, c in q.items():
        for u in (35*j-13, 35*j):
            T[u+2] += c
            T[h-u+2] += c
    T[35*(x+y+z)+2] += 1
    T.subtract(35*u+2 for u in (x, y, z))
    assert min(T.values()) >= 0
    assert all(T[35*j-11] == q[j] for j in range(1, N+1))
    F = []
    for i in (0, 2):
        a, b = 35*lengths[i], 35*lengths[i+1]
        F.append(sorted([a+b, h-a, h-b]))
    Z = sorted([35*(x+y+z), h-35*x, h-35*y, h-35*z])
    return sorted((+T).items()), sorted(F), Z


def pair(x, y, U, W, full=True):
    z = mass(U)
    assert x >= 1 and 1 <= y < z and mass(W) == x+z
    N = 3*x+2*y+2*z
    k = 4*N+2
    a, b, c = map(straight, (x, y, x+y))
    boards = []
    for arms in [(a, b, c, U, W), (a, U, W, b, c)]:
        board = draw(arms)
        assert len(board) == 35*N+14
        T, F, Z = predict(arms, x, y, z)
        assert (T, F, Z) == readings(board)
        if full:
            P = Poset(board)
            width, coeff = polynomial(P)
            assert len(P.sources) == len(P.sinks) == k
            assert next(i for i, v in enumerate(coeff) if v) == k
        boards.append(dict(cells=sorted(board), T=T, F=F, Z=Z, k=k))
    assert boards[0]['T'] == boards[1]['T'] and boards[0]['F'] != boards[1]['F']
    assert boards[0]['Z'] == boards[1]['Z']
    return boards


def pair38(split):
    """The two possible shapes of the rooted three-unit component."""
    boards = []
    for p, lengths in enumerate(shapes(1, 1, 2)):
        L = list(lengths)
        if split:
            L[L.index(3)] = 2
        cells = draw([straight(q) for q in L])
        if split:
            g = ((6, -13), 5, False) if p else ((4, 9), 2, False)
            extra = action(S, g)
            assert not cells & extra and cells & closed(extra) == {g[0]}
            assert extra & closed(cells) == {phi((1, 0), g)}
            cells = cells | extra
        assert len(cells) == 329 and valid(cells)
        P = Poset(cells)
        width, coeff = polynomial(P)
        assert len(P.sources) == len(P.sinks) == 38
        assert next(i for i, v in enumerate(coeff) if v) == 38
        T, F, Z = readings(cells)
        assert [dict(T)[35*j-11] for j in [1, 2, 3]] == ([6, 2, 1] if split else [5, 3, 1])
        assert Z == [140, 259, 294, 294]
        boards.append(dict(cells=sorted(cells), T=T, F=F, Z=Z, k=38,
                           minimum_count=coeff[38], total=sum(coeff), width=width))
    assert boards[0]['T'] == boards[1]['T'] and boards[0]['F'] != boards[1]['F']
    return boards


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='write data under the package directory')
    args = parser.parse_args()
    assert __debug__, 'checks require assertions'
    check = check_local()
    hist = set()
    for W in [straight(5), (ZERO, (2, 0), ZERO), (ZERO, (1, 1), ZERO)]:
        b = pair(1, 1, straight(4), W)
        assert b[0]['k'] == 54
        hist.add(tuple(b[0]['T']))
    assert len(hist) == 3
    both = [pair38(split) for split in (False, True)]
    assert both[0][0]['T'] != both[1][0]['T']
    dump = dict(local=check, pairs=both)
    base = Path(__file__).resolve().parent
    data = base.parent/'data' if base.name == 'code' else base/'data'
    path = data/'branched38.json'
    if args.write:
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps(dump, separators=(',', ':'))+'\n', encoding='utf8', newline='\n')
    assert json.loads(path.read_text('utf8')) == json.loads(json.dumps(dump))
    print('Local states checked', check['states'], 'minimum', check['minimum'])
    print('Checked four order-38 and six order-54 systems, including branching at both lateral sites.')
    print('Order-38 minimum multiplicities and totals',
          [(b['minimum_count'], b['total']) for pair_ in both for b in pair_])


if __name__ == '__main__':
    main()
