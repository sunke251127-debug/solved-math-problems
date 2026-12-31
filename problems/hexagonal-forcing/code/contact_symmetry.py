"""Independent orbit checks on the rows of a catalogue crosswalk.

Stream the original archive, using only tuples, sets and the two integral
generators of the hexagonal lattice isometry group. No Lean tables or
geometric decomposition enter the symmetry test.
"""
import argparse
import csv
import gzip
import json
from collections import Counter
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'
GROUPS = {
    'pivot': ('k9_F-F-2-6-6', 75, 38415, 5561),
    'negative': ('k10_F-2-6-6-6', 84, 817172, 1950),
}


def norm(shape):
    x, y = min(shape)
    return tuple(sorted((u-x, v-y) for u, v in shape))


def symmetries(shape):
    base = norm(shape)
    rot, rev = [], []
    t = shape
    for i in range(6):
        if norm(t) == base:
            rot.append(i)
        if norm([(y, x) for x, y in t]) == base:
            rev.append(i)
        t = [(-y, x+y) for x, y in t]
    assert t == shape and rot[0] == 0
    assert not rev or len(rev) == len(rot)
    return rot, rev


def records(tag):
    name, size, n, total = GROUPS[tag]
    with (DATA / (tag + '_join.csv')).open(encoding='utf8') as rows:
        table = {int(d['row']): d for d in csv.DictReader(rows)}
    assert len(table) == total
    with gzip.open(DATA / 'trees' / (name + '.bin.gz'), 'rb') as stream:
        for i in range(1, n+1):
            w = stream.read(size*2)
            assert len(w) == size*2
            if i in table:
                shape = list(zip(w[::2], (v-128 for v in w[1::2])))
                assert len(set(shape)) == size
                yield table.pop(i), shape
        assert not table and not stream.read(1)


def analyse(tag):
    groups = Counter()
    classes = Counter()
    oriented = 0
    fixed = []
    for row, shape in records(tag):
        rot, rev = symmetries(shape)
        if tag == 'pivot':
            assert bool(rev) == (row['center'] == '1' and row['left'] == row['right'])
        if rev:
            fixed.append(int(row['row']))
        groups[row['center']] += 1
        classes[len(rot), len(rev)] += 1
        oriented += 1 if rev else 2
    result = dict(by_center=dict(sorted(groups.items())),
                  stabilizers=[dict(rotations=r, reflections=f, count=n)
                               for (r, f), n in sorted(classes.items())],
                  up_to_proper_motion=oriented, reflection_rows=fixed)
    return json.dumps(result, indent=2, ensure_ascii=False) + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('group', choices=GROUPS)
    p.add_argument('--write', action='store_true')
    p.add_argument('--row', type=int, help='read one 1-based row number from the original archive')
    a = p.parse_args()
    if a.row is not None:
        for d, cells in records(a.group):
            if int(d['row']) == a.row:
                print(json.dumps(dict(crosswalk=d, cells=cells, symmetries=symmetries(cells))))
                return
        p.error('The specified archive row is outside this subclass.')
    report = analyse(a.group)
    f = DATA / (a.group + '_symmetry.json')
    if a.write:
        f.write_text(report, encoding='utf8', newline='\n')
    assert f.read_text(encoding='utf8') == report
    s = json.loads(report)
    print(a.group, s['stabilizers'], 'oriented', s['up_to_proper_motion'])


if __name__ == '__main__':
    main()
