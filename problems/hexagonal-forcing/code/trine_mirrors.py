"""Symmetric seeds with an exposed pair and a six-cell sink.

Only the coordinates and the variable orders are inputs to lean_trine_mirrors.
This script makes the coordinate search reproducible. Its search is not
used for exclusions. Order permutations from order16.cpp are optional.
"""
import argparse
import csv
import gzip
import json
from catalogue import restore
from lattice import ROOT, Poset
from lattice_types import motions, linear
from terminal import vector, closed
from trees import assignments, choices, attached
from lean57 import shelling
from lean_spectra import tables
from lean_junctions import digit9


def problem(cells):
    dy = 2 - min(y for x, y in cells)
    poly = shelling({(x + 2, y + dy) for x, y in cells})
    _, _, (poset, order, up, down) = tables(poly, pack=digit9)
    assert 1 <= poset.n <= 128
    print(poset.n)
    for i in range(poset.n):
        for matrix in (up, down):
            ids = [j for j in range(poset.n) if (matrix[i] >> j) & 1]
            print(len(ids), *ids)
    for c, d in [(3, 1), (1, 3), (-1, 3), (-3, -1), (-1, -3), (1, -3)]:
        def key(i):
            return min(c * x + d * y for x, y in poset.blocks[order[i]])
        print(*sorted(range(poset.n), key=key))

DATA = ROOT/'data'/'trine_mirrors.json'


def image(B, tag, t=(0, 0)):
    return frozenset(vector(linear(*tag, *u), t) for u in B)


def try_exit(A):
    for i in range(6):
        B = image(A, (i, 0))
        z = max(map(sum, B))
        pair = {p for p in B if sum(p) == z}
        if len(pair) != 2:
            continue
        x, y = min(pair)
        if (x+1, y-1) not in pair or (x, y-1) not in B:
            continue
        (g, u), = [(r, v) for r, v in motions(B).items() if r != (0, 0)]
        if g not in [(4, 1), (1, 1), (3, 0)]:
            continue
        y -= 1
        if g == (1, 1) and x <= u[0]//2:
            continue
        if g == (4, 1) and x+2*y < u[1]+2:
            continue
        if g == (3, 0) and 2*(x+y)+2 < sum(u):
            continue
        P = Poset(B)
        if not any(pair == P.inter[a] for a in P.sinks):
            continue
        assert u[0] % 2 == 0 or g != (1, 1)
        shift = (2-u[0]//2 if g == (1, 1) else 3-x, 0)
        X = image(B, (0, 0), shift)
        C = Poset(X)
        head, = [C.inter[t] for t in C.sinks if len(C.inter[t]) == 6]
        assert x+shift[0] >= 3
        return dict(k={75: 9, 119: 14, 154: 18}[len(A)], g=g, t=motions(X)[g],
                    x=x+shift[0], y=y, shape=sorted(X), fork=sorted(head))


def small():
    raw = gzip.decompress((ROOT/'data/trees/k9_F-F-2-6-6.bin.gz').read_bytes())
    for r in csv.DictReader((ROOT/'data/pivot_join.csv').read_text().splitlines()):
        j = int(r['row'])-1
        A = restore(raw[150*j:150*j+150])
        if len(motions(A)) > 1:
            yield A, '9P'


def large(q, found):
    end = (6, 0, ())
    path = (0, 1, ((1, (end,)),))
    w = int(q == 2)
    for X, L in assignments(q, (w, w)):
        for tag, t in motions(X.S).items():
            if image(L[0].cap(), tag, t) != L[1].cap() or (tag[1] and tag[0] % 2 == 0):
                continue
            label = ('14' if q == 2 else '18')+('H' if not tag[1] else 'E')
            if label in found:
                continue
            for Y in choices(X.S, L[0], (path, end) if w else (path, path)):
                Z = image(Y, tag, t)
                if not closed(Y).isdisjoint(Z):
                    continue
                yield X.S | Y | Z, label
                if label in found:
                    break


def search():
    found = {}
    for job in [small(), large(2, found), large(4, found)]:
        for A, label in job:
            if label in found:
                break
            R = try_exit(A)
            if R:
                found[label] = R
        choices.cache_clear()
        attached.cache_clear()
    assert set(found) == {'9P', '14E', '14H', '18E', '18H'}
    return {k: found[k] for k in sorted(found)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input', action='store_true', help='produce input for order16.cpp')
    p.add_argument('--orders', type=argparse.FileType('r'))
    p.add_argument('--write', action='store_true')
    a = p.parse_args()
    found = search()
    if a.input:
        for row in found.values():
            x0 = min(x for x, y in row['shape'])
            problem([(x-x0, y) for x, y in row['shape']])
        return
    if a.orders:
        perms = [[int(t) for t in line.split()[1:]] for line in a.orders]
    else:
        old = json.loads(DATA.read_text(encoding='ascii'))
        perms = [old[key]['perm'] for key in found]
    assert len(perms) == len(found)
    for r, perm in zip(found.values(), perms):
        assert sorted(perm) == list(range(Poset(r['shape']).n))
        r['perm'] = perm
    raw = json.dumps(found, sort_keys=True, separators=(',', ':'))+'\n'
    if a.write:
        DATA.write_text(raw, encoding='ascii', newline='\n')
    assert DATA.read_text(encoding='ascii') == raw
    print('Verified', *found)


if __name__ == '__main__':
    main()
