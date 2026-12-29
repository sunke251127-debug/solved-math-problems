"""Reproduce the extra extension seeds from the archived small shapes.

A failed trial only discards a candidate. No nonexistence conclusion
depends on the stride in the order-ten catalogue or the ordering of caps.
"""
import argparse
import gzip
import json
from itertools import product

from lattice import Poset, dec
from lean_centre12 import ROOT
from lean_junctions import match_exit, tables, shelling, nodes
from lean_wide_caps import opt_order
from lean_pivot_groups import turn, port
from lean_pivots import info, arms
from lean_room_rays import inertia
from terminal import closed


def change(S, t, b):
    for _ in range(t):
        S = {(-y,x+y) for x,y in S}
    if b:
        S = {(y,x) for x,y in S}
    a,c = map(min,zip(*S))
    return sorted((x-a+2,y-c+2) for x,y in S)


def search(S, k, must):
    if not must <= {inertia(H) for H in Poset(S).inter.values()}:
        return
    for i,j in product(range(6), range(2)):
        A = change(S,i,j)
        P = Poset(A)
        if not must <= {inertia(H) for H in P.inter.values() if max(H)[0]<max(A)[0]}:
            continue
        try:
            pm, ex = match_exit(A)
        except AssertionError:
            continue
        if P.block[ex] not in P.sources:
            continue
        try:
            T = shelling(set(A))
        except AssertionError:
            continue
        sizes, _, view = tables(T, matching=pm)
        z = view[1].index(view[0].block[ex])
        assert not view[3][z]
        mask = ((1<<sizes[2])-1) ^ (1<<z)
        cut, _ = nodes(*view, start=(mask,mask))
        if next(q for q,t in enumerate(cut) if t)!=k:
            continue
        best = opt_order(*view)
        return dict(k=k,targets=sorted(must),cells=A,sequence=best,turn=i,mirror=j)


def pivot(index):
    core, caps, _ = info(index)
    options = []
    for s in caps:
        avoid = closed(set(core)-set(port(*s)))
        moved = (set(turn(X,s)) for X in arms())
        options.append([x for x in moved if avoid.isdisjoint(x)])
    for x,y in product(*options):
        if closed(x).isdisjoint(y):
            yield set(core)|x|y


def paths(k):
    if k<=8:
        for f in sorted((ROOT/'data/optimal').glob(f'k{k}_*.txt.gz')):
            with gzip.open(f,'rt') as fp:
                for i,line in enumerate(fp,1):
                    if line.strip():
                        yield f.name, i, dec(line)
    elif k==9:
        for j in (2,3,4):
            for i,S in enumerate(pivot(j),1):
                yield 'core'+str(j), i, S
    elif k==10:
        for f in ['k10_F-F-2-6-8','k10_F-6-6-7','k10_F-F-4-6-6','k10_F-2-6-6-6']:
            with gzip.open(ROOT/'data/trees'/(f+'.bin.gz'),'rb') as fp:
                for i in range(0,60000,47):
                    fp.seek(i*168)
                    s = fp.read(168)
                    if len(s)<168:
                        break
                    yield f, i+1, set(zip(s[::2],s[1::2]))


def select(k, must):
    for tag,i,S in paths(k):
        z = search(S,k,set(must))
        if z:
            print(k, must, tag, i, 'blocks', len(z['sequence']), flush=True)
            z['source'], z['index'] = tag, i
            return z
    raise ValueError((k,must))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true')
    opts = p.parse_args()
    pairs = [(5,[16,26]), (6,[16,26]), (7,[16,26]), (8,[16,26]), (9,[94]), (9,[136]), (10,[136])]
    records = [select(k,m) for k,m in pairs]
    path = ROOT/'data/room_seeds.json'
    text = json.dumps(records, indent=2)+'\n'
    if opts.write:
        path.write_text(text,encoding='utf8',newline='\n')
    elif path.read_text(encoding='utf8')!=text:
        raise ValueError('Mismatch at '+str(path))


if __name__ == '__main__':
    main()
