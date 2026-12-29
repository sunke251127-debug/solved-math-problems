"""Generate a minimum benzenoid of each possible planar symmetry type.

Use --order K for the list of types, or add --group C1, Cs, C2, D2, C3,
D3 or D6 for an explicit axial-coordinate array. The letters refer to
isometries of the plane, with no out-of-plane motions counted. Cs denotes
one reflection. For Cs use --axis preserve or --axis exchange to specify
the action on the two colour classes of honeycomb vertices. See the Lean
statements PointGroup.spectrum and single_axes.
"""
import argparse
import json

from dihedral import build as triad
from shape_moments import DATA, symmetries
from two_axes import build as four

GROUPS = ('C1', 'Cs', 'C2', 'D2', 'C3', 'D3', 'C6', 'D6')
TYPES = {(1, 0): 'C1', (1, 1): 'Cs', (2, 0): 'C2', (2, 2): 'D2',
         (3, 0): 'C3', (3, 3): 'D3', (6, 0): 'C6', (6, 6): 'D6'}


def allowed(k):
    if k < 1:
        raise ValueError('Expected a positive forcing number')
    if k == 1:
        return ['D6']
    result = []
    if k >= 4:
        result += ['C1', 'Cs']
    if k >= 3:
        result.append('C2')
    if k % 16 in (2, 3, 4, 5, 6, 13, 14):
        result.append('D2')
    if k >= 6 and k % 12 in (3, 6):
        result.append('C3')
    if k == 3 or k % 24 == 6:
        result.append('D3')
    return result


def read(name):
    return json.loads((DATA/(name+'.json')).read_text('ascii'))


def tail(x, y, n):
    T = read('threefold')
    dx, dy = T['offset']
    return {(x-1+b+dy*j, y-1+a+dx*j) for j in range(n) for a, b in T['step']}


def opposite(X, z):
    return {(4-x, z-y) for x, y in X}


def paired(k, kind):
    T, small = read('two_axes'), read('twin_witnesses')
    if k <= 6:
        name = {'C1': 'bare', 'Cs': 'mirror', 'C2': 'half'}[kind]
        return list(map(tuple, small[name+str(k)]))
    if kind == 'C1':
        n, r = divmod(k-7, 4)
    else:
        n, r = divmod(k-7, 8)
    if r <= 2 or kind == 'C1':
        j, z = r+2, 3*r
        A = set(map(tuple, small['hub'] if j == 2 else T[str(j)]['cells']))
        X = {(x, y+z-3) for x, y in T['3']['side']}
        if kind == 'C1':
            Y = (set(map(tuple, small['opposite'])) if n == 0 or z == 0
                 else opposite(X, z))
            return sorted(A | X | Y | tail(10, z, n))
        X |= tail(10, z, n)
    else:
        centre = T[str(r-1)]
        z = centre['z']
        A = set(map(tuple, centre['cells']))
        X = tail(3, centre['y'], n+1)
    Y = opposite(X, z) if kind == 'C2' else {(4-x, x+y-2) for x, y in X}
    return sorted(A | X | Y)


def preserves(k):
    return k >= 5 and k % 8 not in (0, 7)


def same_colour(k):
    if not preserves(k):
        raise ValueError('Cs preserving both colours requires k >= 5 and k mod 8 in 1..6')
    if k <= 10:
        return list(map(tuple, read('even_witnesses')[str(k)]['cells']))
    n, r = divmod(k-3, 8)
    j = r+3
    if j <= 6:
        E = read('two_axes')[str(j)]
        x, y, t = 3, E['y'], E['z']+2
    else:
        E = read('even_witnesses')[str(j)]
        x, y = E['start']
        t = E['t']
    A = set(map(tuple, E['cells']))
    X = tail(x, y, n)
    return sorted(A | X | {(a, t-a-b) for a, b in X})


def build(k, kind, axis=None):
    if axis is not None:
        if kind != 'Cs' or axis not in ('exchange', 'preserve'):
            raise ValueError('Only Cs takes an axis choice')
        if axis == 'preserve':
            return same_colour(k)
    if kind not in allowed(k):
        raise ValueError('Available types at this order: '+', '.join(allowed(k)))
    if k == 1:
        return [(0, 0)]
    if k == 2:
        return list(map(tuple, read('twin_witnesses')['hub']))
    if kind == 'D2':
        return four(k)
    if kind in ('C3', 'D3'):
        return triad(k, chiral=(kind == 'C3'))
    return paired(k, kind)


def test():
    from lattice import Poset, valid
    from frontier import spectrum
    count = cross = 0
    for k in range(1, 101):
        h = 1 if k == 1 else 13 if k == 2 else (35*k-14)//4
        for name, axis in [(kind, None) for kind in GROUPS]+[('Cs', 'preserve')]:
            if name not in allowed(k) or (axis == 'preserve' and not preserves(k)):
                try:
                    build(k, name, axis)
                except ValueError:
                    continue
                raise AssertionError((k, name))
            X = build(k, name, axis)
            assert len(X) == len(set(X)) == h, (k, name)
            assert valid(X), (k, name)
            if k <= 12:
                assert min(spectrum(Poset(X))) == k, (k, name)
                cross += 1
            rot, axes = symmetries(X)
            assert TYPES[len(rot), len(axes)] == name, (k, name, rot, axes)
            if name == 'Cs':
                assert (axes[0] % 2 == 0) == (axis == 'preserve'), (k, axis, axes)
                if axis is None:
                    assert X == build(k, name, 'exchange')
            count += 1
        if k >= 4:
            assert allowed(k) == allowed(k+48)
            assert (len(allowed(k)) == 6) == (k % 24 == 6)
    print('Checked area, disk condition and symmetry on', count, 'shapes for 1 <= k <= 100')
    print('Recomputed maximum-independent-set forcing minima on', cross, 'shapes for 1 <= k <= 12')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    arg = parser.add_mutually_exclusive_group(required=True)
    arg.add_argument('--order', type=int, metavar='K')
    arg.add_argument('--test', action='store_true')
    parser.add_argument('--group', choices=GROUPS)
    parser.add_argument('--axis', choices=('exchange', 'preserve'))
    args = parser.parse_args()
    if args.axis and args.group != 'Cs':
        parser.error('--axis requires --group Cs')
    if args.test:
        test()
    else:
        try:
            print(json.dumps(allowed(args.order) if not args.group
                             else build(args.order, args.group, args.axis)))
        except ValueError as err:
            parser.error(str(err))
