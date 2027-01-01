"""Five initial arms with up to eleven independent attachments.
The root, four possible extensions and the active addresses determine every cell.
"""
import argparse
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent/'code'))
from five_arms import (S, SITES, CORE, O, BRANCH, action, transform, orientations, valid,
                       closed, phi, Poset)
from groves import arms, merge, profiles, signature
from split38 import polynomial, readings
from itertools import product

ROOTS = (28, 20, 24, 0, 32)
PORTS = (1, 2, 3, 2, 3)
POSES = (
    (((-12,12), 1, True),),
    (((-10,0), 3, False), ((-7,-3), 4, False), ((-22,6), 3, False),),
    (((8,-10), 2, True), ((11,-12), 3, True), ((14,-11), 0, False), ((2,-16), 2, True), ((6,-17), 5, False), ((-4,-22), 2, True),),
    (((16,0), 1, False), ((18,-3), 0, False), ((22,6), 1, False),),
    (((-3,14), 1, True), ((-1,15), 0, True), ((2,13), 5, True), ((-15,20), 1, True), ((-13,21), 0, True), ((-27,26), 1, True),),
)
X = [transform(orientations(BRANCH)[r], O, 0, u, t)
     for r, (u, t, _) in zip(ROOTS, SITES)]
BOARD = CORE.union(*X)
SOCK = {(0, 0), (0, -1)}

# Code for a rooted tree of size j <= 4: order by decreasing number of unary steps.
# With index d denoting the first grandchild at the continuation of child 0.
def patterns(d):
    result = {(1,): (), (1, 2): (0,)}
    if d >= 2:
        result[(1, 2, 3)] = (0, d)
        result[(1, 1, 3)] = (0, 1)
    if d == 3:
        result[(1, 2, 3, 4)] = (0, d, d+2)
        result[(1, 1, 3, 4)] = (0, d, d+1)
        result[(1, 1, 2, 4)] = (0, 1, d)
        result[(1, 1, 1, 4)] = (0, 1, 2)
    return result


def insert(whole, g):
    U = action(S, g)
    assert action(SOCK, g) <= whole and not U & whole
    assert closed(whole) & U == {phi((1, 0), g)}
    assert closed(U) & whole == {g[0]}
    return whole | U


def draw(qs):
    B = BOARD
    active = []
    for i, q in enumerate(qs):
        selected = patterns(PORTS[i])[q]
        active.append(selected)
        for j in selected:
            B = insert(B, POSES[i][j])
    return B, active


def representative(t):
    all_choices = ([q for q in patterns(d) if len(q) == m]
                   for m, d in zip(arms(t), PORTS))
    classes = {}
    for qs in product(*all_choices):
        alt = tuple(qs[j] for j in (0, 3, 4, 1, 2))
        classes.setdefault(merge(*qs), (qs, alt))
    assert set(classes) == profiles(t)
    return classes


def check(t, full=True):
    n = sum(arms(t))
    k = 4*n+2
    classes = representative(t)
    result = []
    for q, pair in sorted(classes.items()):
        tables = []
        for qs in pair:
            B, active = draw(qs)
            assert len(B) == 35*n+14 and valid(B)
            T, F, Z = readings(B)
            assert tuple(T) == signature(t, q)
            m = None
            if full:
                P = Poset(B)
                width, coeff = polynomial(P)
                m = (coeff[k], sum(coeff))
                assert len(P.sources) == len(P.sinks) == k
                assert next(i for i, v in enumerate(coeff) if v) == k
            tables.append((F, Z, active, m))
        assert tables[0][0] != tables[1][0] and tables[0][1] == tables[1][1]
        result.append((q, tables))
    return result


pins = [g for W,d in zip(POSES,PORTS) for g in W[:d]]
CASES = [(1,1,2), (1,1,3), (2,1,2), (1,2,3)]


def main(full=False):
    assert __debug__, 'checks require assertions'
    B = BOARD
    for W in POSES:
        for g in W:
            B = insert(B, g)
    assert len(B) == 14+35*24 and valid(B)
    for t, expected in zip(CASES, [2,6,6,8]):
        out = check(t,full)
        assert len(out) == expected
        print(t, len(out), 'tables,', 2*len(out), 'boards,', 14+35*sum(arms(t)), 'cells')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='also compute forcing polynomials')
    main(parser.parse_args().full)
