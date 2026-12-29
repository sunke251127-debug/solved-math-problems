"""First representatives of all 23 combinations of junction data and stabilizers.

The table is used to check coverage, not to decide the properties of a
supplied example. For each of those we rebuild the embedded graph, the
two incidence trees and the affine symmetry group from its coordinates.
The universal proof and the minimum total size are in JointGallery.lean.
"""
import argparse
import json
from math import sqrt
from pathlib import Path

from blockcheck import solve
from catalogue import key
from chain import H
from cuts import certificate, sharp_data
from grid_gallery import pt, text, line, pin, tag, num, HALF, INK, BLUE, RED
from lattice import Poset
from lattice_types import DATA, motions, labels, example, standard, model

BOOK = DATA / 'joint_gallery.json'
ART = DATA / 'joint_gallery.svg'
SOURCES = ('k9q2', 'k10q2', 'k10q4', 'k10q7', 'k13q5', 'k14q2', 'k14q5', 'k18q4')
SEEDS = ('9P', '14H', '14E', '18H', '18E')
# An asymmetric representative exists in every nonzero mode.
MODES = ((1, 0, 2, 9, (1, 2)), (1, 1, 2, 10, (2,)), (1, 0, 4, 10, (2,)),
         (1, 0, 7, 10, (2,)), (1, 0, 5, 13, (1, 2)), (1, 1, 5, 14, (2,)),
         (2, 0, 2, 14, (2,)), (2, 0, 4, 18, (2,)))


def pairs(k):
    assert k > 0
    for name in labels(k):
        v = int(name == 'Cs-preserve' and k >= 9 and k % 8 == 1)
        yield v, 0, 2*v, name
    for v, loss, q, start, residues in MODES:
        if k >= start and k % 4 in residues:
            yield v, loss, q, 'C1'
    if k >= 14 and k % 4 == 2:
        q = 2 if k % 8 == 6 else 4
        yield 2, 0, q, 'C2-face' if q == 2 else 'C2-edge'
        yield 2, 0, q, 'Cs-exchange'


def census():
    first = {}
    for k in range(1, 63):
        row = list(pairs(k))
        assert len(set(row)) == len(row) <= 17
        assert (len(row) == 17) == (k >= 30 and k % 24 == 6)
        if k >= 15:
            assert row == list(pairs(k+48))
        for x in row:
            first.setdefault(x, k)
    assert len(first) == 23 and max(first.values()) == 18
    assert sum(map(H, first.values())) == 1712
    for orders in ((1, 9, 18, 30), (1, 3, 9, 14, 18)):
        assert {x for k in orders for x in pairs(k)} == set(first)
    return first


def cases():
    seen = set()
    for k in range(1, 7):
        for name in labels(k):
            if name not in seen:
                seen.add(name)
                yield name, k, example(k, name)['cells']
    for name in SOURCES:
        d = json.loads((DATA/'junctions'/(name+'.json')).read_text())
        yield name, d['k'], d['cells']
    sym = json.loads((DATA/'trine_mirrors.json').read_text())
    for name in SEEDS:
        yield name, sym[name]['k'], sym[name]['shape']


def verify(exe, name, k, cells):
    label, grid = standard(frozenset(map(tuple, cells)))
    assert motions(grid) == model(label) and len(grid) == H(k)
    p = Poset(grid)
    result = certificate(p)
    costs = sharp_data(p, k, result)
    pat = sorted(0 if q == 4 and d == 0 else q for q, d, _ in costs)
    forks = [t for t in p.terminals if sum(bool(c & p.touch[t]) for c in p.other) == 3]
    rooms = sorted(sorted(p.inter[t]) for t in forks)
    assert all(len(t) == 6 for t in rooms)
    losing = sum(w < 0 for a in result.get('regions', []) for w in a['incidence'].values())
    q, marked = 0, []
    if forks:
        (q, marked), = [(a['q'], sorted(c)) for a, c in zip(result['regions'], p.other) if a['D']]
        assert all(p.touch[t].intersection(marked) for t in forks)
    stats, = solve(exe, len(grid), k, key(frozenset(grid)), pat)
    nv, ne, blocks, sources, sinks, f, total, cheapest, v, loss = stats
    assert (nv, ne) == (len(p.g), sum(map(len, p.g.values()))//2)
    assert (blocks, sources, sinks) == (p.n, len(p.sources), len(p.sinks))
    assert f == sources == sinks == k and (v, loss) == (len(forks), losing)
    if k <= 6:
        counts = p.dist()
        assert (sum(counts.values()), min(counts), counts[k]) == (total, k, cheapest)
    return dict(source=name, k=k, h=len(grid), mode=[v,loss,q], group=label,
                vertices=nv, edges=ne, components=blocks, maximum_sets=total,
                least_forced_sets=cheapest, cells=grid, junctions=rooms, central=marked)


def examples(exe):
    first = census()
    rows = []
    for name, k, cells in cases():
        row = verify(exe, name, k, cells)
        assert first.pop((*row['mode'], row['group'])) == k
        rows.append(row)
    assert not first
    return rows

TILE = '#c7e5df'
GATE = '#ffc352'
CORE = '#6973bf'
LIGHT = '#f1f6f7'
MUTED = '#3b6374'
W = 1840
PAD = 32
GAP = 16
R = 1/sqrt(3)
CORNERS = ((0, R), (.5, R/2), (.5, -R/2), (0, -R), (-.5, -R/2), (-.5, R/2))
DIRECTIONS = ((HALF, -.5), (.5, -HALF), (0., -1.), (-.5, -HALF), (-HALF, -.5), (-1., 0.))


def panel(row, j, index, columns, y0, height):
    width = (W-2*PAD+GAP)/columns-GAP
    x0 = PAD + (width+GAP)*(j % columns)
    y0 += (height+GAP)*(j//columns)
    cx, cy = x0+width/2, y0+height/2+34
    label, k, group = row['mode'], row['k'], row['group']
    yield tag('rect', x=x0, y=y0, width=width, height=height, rx=16, fill=LIGHT)
    yield tag('circle', cx=x0+30, cy=y0+31, r=18, fill=INK)
    yield text(x0+30, y0+37, f'{index:02d}', 17, 'white', 700)
    title = group.replace('-', ' / ') if columns != 4 else 'C1'
    yield text(cx, y0+40, title, 24, INK, 700)
    triple = ', '.join(map(str, label))
    yield text(cx, y0+72, f'({triple})  /  k = {k}  /  h = {row["h"]}', 20, MUTED)
    px, py = zip(*(pt(*z) for z in row['cells']))
    dx, dy = (min(px)+max(px))/2, (min(py)+max(py))/2
    wx, wy = width/2-17, (height-100)/2
    scale = min(108, (2*wx-14)/(max(px)-min(px)+1),
                (2*wy-14)/(max(py)-min(py)+2*R))

    def screen(x, y):
        return cx+(x-dx)*scale, cy+(y-dy)*scale

    three = {z for room in row['junctions'] for z in room}
    special = set(row['central'])
    for z in row['cells']:
        x, y = pt(*z)
        points = ' '.join(','.join(map(num, screen(x+a, y+b))) for a, b in CORNERS+CORNERS[:1])
        fill = GATE if z in three else CORE if z in special else TILE
        yield tag('polygon', points=points, fill=fill, stroke=INK,
                  stroke_width=min(1.35, scale*.052), stroke_linejoin='round')
    ox, oy = screen(.5 if group.endswith('-edge') else 0., 0.)
    for i, rev in model(group):
        if not rev:
            continue
        a, b = DIRECTIONS[i]
        t = a*(cx-ox)+b*(cy-oy)
        x, y = ox+a*t, oy+b*t

        def endpoint(sign):
            u, v = a*sign, b*sign
            tu = (wx-(x-cx)*(1 if u > 0 else -1))/max(abs(u), 1e-9)
            tv = (wy-(y-cy)*(1 if v > 0 else -1))/max(abs(v), 1e-9)
            return x+min(tu, tv)*u, y+min(tu, tv)*v

        yield line(endpoint(-1), endpoint(1), BLUE if i % 2 else RED)
    if group != 'C1' and not group.startswith('Cs'):
        yield pin(ox, oy)


def render(rows):
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1840" height="2310" viewBox="0 0 1840 2310">',
           '<title>First examples of the 23 joint signatures</title>',
           '<desc>Signatures record three-region terminals, negative incidences, central valency and the lattice stabilizer. Each example has the fewest cells for its signature.</desc>',
           '<rect width="1840" height="2310" fill="white"/>',
           '<g font-family="Arial, Helvetica, sans-serif">',
           text(W/2, 65, '23 joint signatures of minimum hexagonal systems', 44, INK, 700),
           text(W/2, 111, '(three-region terminals, negative incidences, central valency)     /     k = forcing number     /     h = number of cells', 24, MUTED)]
    for caption, start, stop, ypos, n, h in (
            ('No three-region terminal', 0, 10, 202, 5, 300),
            ('Three-region terminals without symmetry', 10, 18, 912, 4, 397),
            ('Three-region terminals with symmetry', 18, 23, 1816, 5, 396)):
        out.append(text(W/2, ypos-26, caption, 31, INK, 700))
        for j, row in enumerate(rows[start:stop]):
            out.extend(panel(row, j, j+start+1, n, ypos, h))
    for x, color, caption in ((80, GATE, 'Three-region terminal'), (452, CORE, 'Central region')):
        out.extend((tag('rect', x=x, y=2251, width=26, height=26, rx=4, fill=color, stroke=INK),
                    text(x+(162 if x == 80 else 124), 2272, caption, 23, MUTED)))
    out.extend((line((738, 2264), (810, 2264), RED), text(967, 2272, 'Preserves vertex colours', 23, MUTED),
                line((1153, 2264), (1225, 2264), BLUE), text(1375, 2272, 'Exchanges vertex colours', 23, MUTED),
                pin(1564, 2264), text(1688, 2272, 'Rotation centre', 23, MUTED),
                '</g>', '</svg>'))
    return '\n'.join(out)+'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--blocks', type=Path)
    parser.add_argument('--order', type=int, help='print all realizable joint labels at k')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.order is not None:
        if args.order < 1:
            parser.error('order must be positive')
        for v, n, q, name in pairs(args.order):
            print(v, n, q, name)
        return
    if not args.blocks:
        parser.error('supply --blocks or --order')
    rows = examples(args.blocks)
    for file, data in ((BOOK, json.dumps(rows, sort_keys=True, separators=(',', ':'))+'\n'),
                       (ART, render(rows))):
        if args.write:
            file.write_text(data, encoding='utf-8', newline='\n')
        assert file.read_bytes() == data.encode('utf-8'), file.name
    print('Verified 23 earliest representatives on 1712 cells')


if __name__ == '__main__':
    main()
