"""Two arrangements of thirteen sockets and kernel-compatible tree choices.

The source data are the five initial arm labels, their order and the
placements of the socket heads. Every other cell is constructed below.
"""
from functools import cache
from itertools import product
from pathlib import Path
import argparse
import sys
HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent/'code'))

from garden import insert
from comb import LOW, HIGH
from five_arms import (O, V, S, SITES, BRANCH, CORE, orientations, transform,
                       phi, action, valid, Poset)
from groves import arms, profiles, trees, merge, signature
from split38 import polynomial, readings


# The physical arms occur at positions (0, 1, 2, 3, 4) in the order used by the formula.
COURT = (
    (44, 20, 2, 1, 42), (0, 1, 2, 3, 4), (
        ((((-14, 9), 1, True), 2), (((-13, 6), 2, True), 1),),
        ((((-7, -3), 4, False), 1),),
        ((((1, -10), 2, True), 3), (((4, -12), 3, True), 1), (((6, -11), 4, True), 1),),
        ((((18, -3), 0, False), 3), (((15, 0), 1, False), 1), (((17, -5), 5, False), 1),),
        ((((-6, 15), 2, False), 4), (((-3, 14), 1, False), 2), (((-7, 13), 3, False), 1), (((-1, 11), 0, False), 1),),
    ))

# The physical arms occur at positions (0, 1, 3, 2, 4) in the order used by the formula.
FIELDSIDE = (
    (31, 38, 24, 1, 30), (0, 1, 3, 2, 4), (
        ((((-14, 12), 3, False), 2), (((-12, 9), 4, False), 1),),
        ((((0, -10), 4, False), 3), (((-2, -7), 3, False), 1), (((3, -11), 5, False), 1),),
        ((((11, -12), 3, True), 1),),
        ((((15, 0), 1, False), 4), (((18, -3), 0, False), 2), (((12, 1), 2, False), 1), (((17, -5), 5, False), 1),),
        ((((-2, 15), 2, False), 3), (((-3, 13), 3, False), 1), (((1, 14), 1, False), 1),),
    ))

PAIRS = [('Court',COURT), ('Fieldside',FIELDSIDE)]
PARAMETERS = [(1,1,4), (2,1,3), (1,2,4), (3,1,2), (2,2,3)]
KIDS = [(V,0,False),LOW,HIGH]
CAPS = {1: (), 2: (1,), 3: (2,1), 4: (3,1,1)}


def start(design):
    Q, order, groups = design
    return CORE.union(*(transform(orientations(BRANCH)[q],O,0,u,r)
                        for q,(u,r,_) in zip(Q,SITES,strict=True)))


def compose(g, f):
    p,t,b = g
    q,s,c = f
    res = phi(q,g), (t-s if b else t+s)%6, b != c
    assert action(S,res) == action(action(S,f),g)
    return res


@cache
def full_packet(g,a):
    return (g,) + tuple(v for f,b in zip(KIDS,CAPS[a])
                        for v in full_packet(compose(g,f),b))


@cache
def choices(capacities):
    # A forest with at most one rooted tree per socket.
    catalog = {}
    for option in product(*([()]+[v for i in range(1,a+1)
                                    for v in sorted(trees(i))] for a in capacities)):
        catalog.setdefault(merge(*option), option)
    return catalog


def reserve(group, q):
    use = choices(tuple(a for _,a in group))[q]
    poses = []
    for (g,a), v in zip(group,use,strict=True):
        if v:
            poses.append(g)
            children = [(compose(g,f), d) for f,d in zip(KIDS,CAPS[a])]
            poses.extend(reserve(children, v[:-1]))
    assert len(poses) == len(q)
    return poses


def draw(design, qs):
    Q, order, groups = design
    B = start(design)
    for j,q in zip(order,qs,strict=True):
        assert q[-1] == len(q)
        for g in reserve(groups[j],q[:-1]):
            B = insert(B,g)
    return B


def check_base(design):
    Q, order, groups = design
    B = start(design)
    assert valid(B) and len(B) == 189
    for group in groups:
        for i in range(1,len(group)+2):
            for q in sorted(trees(i)):
                assert len(reserve(group,q[:-1])) == i-1
        for g,a in group:
            for f in full_packet(g,a):
                B = insert(B,f)
    assert valid(B)
    return len(B)


def attainable(design,qs):
    Q,order,groups=design
    return all(q[:-1] in choices(tuple(a for _,a in groups[j]))
               for j,q in zip(order,qs,strict=True))


def reverse(qs):
    return [qs[j] for j in [0,3,4,1,2]]


def samples(t):
    result = {}
    for qs in product(*(sorted(trees(i)) for i in arms(t))):
        if attainable(COURT,qs) and attainable(FIELDSIDE,reverse(qs)):
            result.setdefault(merge(*qs),qs)
    if t in PARAMETERS:
        assert set(result) == profiles(t)
    else:
        assert set(result) < profiles(t)
    return sorted(result.items())


def check(t,full=False):
    n = sum(arms(t))
    k = 2+4*n
    h = 14+35*n
    distinct = set()
    rows = []
    for q,qs in samples(t):
        Fs,Zs,polys = [],[],[]
        for design,ws in [(COURT,qs), (FIELDSIDE,reverse(qs))]:
            B = draw(design,ws)
            assert len(B) == h and valid(B)
            T,F,Z = readings(B)
            assert tuple(T) == signature(t,q)
            Fs.append(F)
            Zs.append(Z)
            if full:
                P = Poset(B)
                assert len(P.sources) == len(P.sinks) == k
                _,coeff = polynomial(P)
                assert next(j for j,c in enumerate(coeff) if c) == k
                polys.append((coeff[k],sum(coeff)))
        assert Fs[0] != Fs[1] and Zs[0] == Zs[1]
        distinct.add(tuple(T))
        rows.append((q,qs,polys))
    assert len(distinct) == len(rows)
    return rows


def main(full=False):
    assert __debug__, 'checks require assertions'
    for name,design in PAIRS:
        print(name,check_base(design),'cells with all reservations filled')
    for t,r in zip(PARAMETERS+[(1,1,5),(2,1,4)],[20,17,26,26,26,17,26],strict=True):
        out=check(t,full)
        assert len(out)==r
        print(t,r,'different tables,',2*r,'boards,',14+35*sum(arms(t)),'cells')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true',help='also compute all forcing polynomials')
    main(p.parse_args().full)
