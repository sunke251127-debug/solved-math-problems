"""Build a 120-degree symmetric optimum at every admissible k >= 3.

Write axial coordinates as a JSON array. The four source lists are shared with
lean_threefold.py. The proof of the construction is in ArmGrow and ArmJoin.
"""
import argparse
import json
from shape_moments import DATA, symmetries


def build(k):
    n,r = divmod(k, 12)
    if r not in (3, 6) or n < 0:
        raise ValueError('A threefold optimum with k >= 3 requires k mod 12 in {3,6}')
    parts = json.loads((DATA/'threefold.json').read_text(encoding='ascii'))
    if n == 0:
        return list(map(tuple, parts['centre' if r==3 else 'single']))
    dx,dy = parts['offset']
    X = set(map(tuple,parts['centre']))
    for j in range(n):
        arm = parts['last' if r==6 and j==n-1 else 'step']
        for a,b in arm:
            x,y = a+dx*j,b+dy*j
            X.update(((x,y),(-x-y,x),(y,-x-y)))
    assert len(X)==(35*k-14)//4
    return sorted(X)


def test():
    for n in (0,1,2,3,6,10,32):
        for r in (3,6):
            k = 12*n+r
            X = build(k)
            turns,flips = symmetries(X)
            assert turns==[0,2,4]
            assert len(set(X))==len(X)==(35*k-14)//4
            print(k,len(X),len(turns),len(flips))


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument('--order', type=int, metavar='K')
    group.add_argument('--test',action='store_true')
    args = p.parse_args()
    if args.test:
        test()
    else:
        print(json.dumps(build(args.order)))
