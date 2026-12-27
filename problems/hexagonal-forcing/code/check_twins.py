"""Independent small-parameter checks on the cell lists in TwinBatch*.
Compute congruences with all 12 symmetries, and frequencies by a full
frontier sweep, without using the selected matching or the port tables.
"""
import argparse
import ast
from collections import Counter
from itertools import product
import json
import re
from lattice import ROOT, Poset, canon
from frontier import spectrum
from polynomial import spectrum as predicted


def from_sources():
    tiles={}
    pat=r'namespace Twin(\d+)_(\d+).*?def cells : List Pt := (\[.*?\])'
    for file in sorted((ROOT/'formal').glob('TwinBatch*.lean')):
        for k,j,body in re.findall(pat,file.read_text(encoding='utf-8'),re.S):
            key=(int(k),int(j))
            assert key not in tiles
            tiles[key]=frozenset(ast.literal_eval(body))
    assert len(tiles)==50
    return tiles


def extend(A,B):
    assert max(A)==(0,0) and min(B)==(1,0)
    x,y=max(B)
    return frozenset((a-x,b-y) for a,b in A | B)


def run():
    tiles=from_sources()
    rows=[]
    for k in range(7,20):
        n,r=divmod(k-3,4)
        p=(2,4,10,28)[r]
        actual=Counter()
        target=predicted(k)
        assert min(target)==k and max(target)==k+3+5*n and target[max(target)]==2*4**n
        for a in range(p):
            for line in product(range(6),repeat=n):
                cells=tiles[(r+3,a)]
                for j in line:
                    cells=extend(cells,tiles[(35,j)])
                assert len(cells)==22+35*n+9*r
                actual[canon(cells)]+=1
                assert spectrum(Poset(cells))==target
        answer=(p*6**n if r else 2*6**n-2**(n+1)+2**((n+1)//2))
        assert sum(actual.values())==p*6**n and max(actual.values())<=2 and len(actual)==answer
        row=dict(k=k,cells=len(cells),words=sum(actual.values()),classes=len(actual),
                 twice=sum(1 for v in actual.values() if v==2),total=sum(target.values()),
                 frequencies=list(target[j] for j in range(k,max(target)+1)))
        rows.append(row)
        print(k,row['words'],row['classes'],row['twice'],row['total'],flush=True)
    return json.dumps(rows,indent=2)+'\n'


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    data=run()
    path=ROOT/'data'/'twins.json'
    if args.write:
        path.write_text(data,encoding='utf-8',newline='\n')
    if path.read_text(encoding='utf-8')!=data:
        raise ValueError(path)
