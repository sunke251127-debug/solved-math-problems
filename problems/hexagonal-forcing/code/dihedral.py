"""Emit a minimizing set of hexagons with prescribed threefold symmetry.

--order K builds a shape with a reflection and a 120-degree rotation.
With --chiral it builds a shape with a 120-degree rotation and no reflection.
The proofs are in DihedralSpectrum and RotatingOnly. Output is a JSON
list of axial coordinate pairs.
"""
import argparse
import json

from shape_moments import DATA, symmetries
from threefold import build as threefold


def build(k, chiral=False):
    if chiral:
        if k < 6 or k % 12 not in (3, 6):
            raise ValueError("The chiral case requires k >= 6 and k mod 12 in {3,6}")
        return threefold(k)
    if k == 3:
        return threefold(k)
    if k < 6 or k % 24 != 6:
        raise ValueError("The mirror case requires k = 3 or k >= 6 with k mod 24 = 6")
    cells = set(map(tuple, json.loads((DATA/'mirror_center.json').read_text('ascii'))))
    arm = json.loads((DATA/'threefold.json').read_text('ascii'))
    dx, dy = arm['offset']
    for j in range(k//24):
        for a, b in arm['step']:
            # Translate first, then lift and reflect as in SixGeometry.
            u, v = b + dy*j, a + dx*j + 3
            for x, y in ((u, v), (-u, u+v)):
                cells.update(((x, y), (-x-y, x), (y, -x-y)))
    assert len(cells) == (35*k-14)//4
    return sorted(cells)


def test():
    for k in (1, 2, 3, 4, 6, 9, 15, 18, 27, 30, 39, 42, 54, 78, 126, 198):
        for chiral in (False, True):
            possible = (k >= 6 and k % 12 in (3, 6)) if chiral else (k == 3 or k % 24 == 6)
            if not possible:
                try:
                    build(k, chiral)
                except ValueError:
                    continue
                raise AssertionError(k)
            X = build(k, chiral)
            turns, flips = symmetries(X)
            assert turns == [0, 2, 4] and len(flips) == (0 if chiral else 3)
            assert len(set(X)) == len(X) == (35*k-14)//4
            print(k, len(X), len(turns), len(flips))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument('--order', type=int, metavar='K')
    group.add_argument('--test', action='store_true')
    p.add_argument('--chiral', action='store_true')
    args = p.parse_args()
    if args.test:
        test()
    else:
        print(json.dumps(build(args.order, args.chiral)))
