"""Recognize the terminal at the exposed end of every arm used by the order-ten pairs.

The coordinates below supply witnesses only. The full occupied neighbourhood,
the attachment site and membership in the seven-piece list are checked by Lean.
"""
from functools import cache
from lean_catalogue8 import (all_orbits, usable_ids, sets, pose, points, header,
                             bump, turn, port, map_S, base, stem, transforms, seat, arr)
from lean_assembly import front
from room_windows import windows, pose as linear, PAIRS, shift
from lean_centre12 import save, check
from lean_nine_arms import arm_ref


@cache
def pairs6():
    return list(all_orbits())


@cache
def used6():
    return sorted({i for n,j,c,s,t,*_ in pairs6()
                   for v in (s,t) for i in usable_ids(c,v,sets()[8])})


@cache
def transform(X,B):
    for j,(R,L) in enumerate(PAIRS):
        for i in range(6):
            for b in range(2):
                Q=[linear(x,y,i,b) for x,y in R]
                V=[linear(x,y,i,b) for x,y in L]
                x,y=min(X)
                a,c=min(Q)
                if shift(Q,x-a,y-c)==X and shift(V,x-a,y-c)==B:
                    return j,((x-a,y-c),i,b)
    raise AssertionError('No orientation')


def data(L):
    U=front|set(L)
    _,X,B=next(w for w in windows(U|{(0,0)}) if (0,0) in w[2])
    j,g=transform(X,B)
    A,P=PAIRS[j]
    return f'({points(A)},{points(P)})', pose(g)


def stamp(label, ref, rows, ids, size=10):
    for a in range(0,len(ids),size):
        n=f'ShoreInk{label}x{a//size}'
        out=header('ShoreHooks','Tails'+label)
        out+=['open Shores Rooms','']
        for d in ids[a:a+size]:
            form,z=data(rows[d])
            out += [f'theorem stamped{label}x{d} : Hooks 0 basePair.toFinset {ref}row{d}.toFinset :=',
                    f'  from_print (u:={form}) (g:={z}) (by decide +kernel)','']
        save('lean_shore_long' if label=='W' else 'lean_shores',n,out)


def main():
    stamp('P8','addP8',sets()[8],used6())


if __name__=='__main__':
    check(main)
