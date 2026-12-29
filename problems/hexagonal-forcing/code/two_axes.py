"""Construct a minimum-area system with two perpendicular reflection axes.

For k >= 3 and k mod 16 in {2,3,4,5,6,13,14}, return axial coordinates as
a JSON array. Lean checks arbitrary k in PairSpectrum.lean.
"""
import argparse
import json
from shape_moments import DATA, symmetries


def build(k):
    n, r = divmod(k, 16)
    if k < 3 or r not in (2, 3, 4, 5, 6, 13, 14):
        raise ValueError('Expected k >= 3 with k mod 16 in {2,3,4,5,6,13,14}')
    seed = r-10 if r in (13, 14) else r
    source = json.loads((DATA/'two_axes.json').read_text('ascii'))[str(seed)]
    cells = set(map(tuple, source['cells']))
    z, y = source['z'], source['y']
    x = 3
    arm = set()
    if r != seed:
        arm.update(map(tuple, source['side']))
        x = 10
    table = json.loads((DATA/'threefold.json').read_text('ascii'))
    dx, dy = table['offset']
    for j in range(n):
        arm.update((x-1+b+dy*j, y-1+a+dx*j) for a, b in table['step'])
    for a, b in arm:
        cells.update(((a, b), (4-a, a+b-2), (4-a, z-b), (a, z+2-a-b)))
    assert len(cells) == (35*k-14)//4
    return sorted(cells)


def test():
    for k in range(3, 100):
        if k % 16 not in (2, 3, 4, 5, 6, 13, 14):
            try:
                build(k)
            except ValueError:
                continue
            raise AssertionError(k)
        cells = build(k)
        turns, mirrors = symmetries(cells)
        assert turns == [0, 3] and len(mirrors) == 2
        assert len(set(cells)) == len(cells) == (35*k-14)//4
        print(k, len(cells), len(turns), len(mirrors))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument('--order', type=int, metavar='K')
    g.add_argument('--test', action='store_true')
    args = p.parse_args()
    if args.test:
        test()
    else:
        print(json.dumps(build(args.order)))
