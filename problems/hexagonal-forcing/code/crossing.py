"""Verify the moving-region differences by exact integer polynomial arithmetic.

Run without arguments to recheck the table, or --n N --position J for one
histogram. Shapes come from the independent three-state calculation in
joint_chain.py, with a direct reconstruction from cells for small n.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from joint_chain import ROOT, Poset, cells, moments, spectrum, transfer


def mul(*args):
    prod = [1]
    for w in args:
        z = [0]*(len(w)+len(prod)-1)
        for i,a in enumerate(prod):
            for j,b in enumerate(w):
                z[i+j] += a*b
        prod = z
    return prod


def sub(a,b):
    return [x-y for x,y in zip(a,b+[0]*(len(a)-len(b)))]


def evaluate(a,t):
    v = 0
    for x in reversed(a):
        v = x+v*t
    return v


Q = [-7,10,32,36,15,2]
TR = mul([4],[1,1],[9,18,18,6,1])
DET = mul([16],[1,2,1],[1,0,2,0,1])
F = mul([32],[-1,1],*([[1,1]]*6),Q)


@lru_cache(None)
def wave(i):
    if not i:
        return [1]
    if i==1:
        return TR
    a = sub(mul(TR,wave(i-1)),mul(DET,wave(i-2)))
    assert min(a)>0
    return a


def shape(n,i):
    return (0,)*i+(1,)+(0,)*(n-i)


def check():
    den = 10**12
    lo,hi = 300532219847,300532219848
    assert evaluate(Q,Fraction(lo,den)) < 0 < evaluate(Q,Fraction(hi,den))
    data = dict(quintic=Q, interval=[lo,hi,den], tables=[])
    for n in range(1,17):
        rows = []
        k = 4*n+4
        for i in range(n//2+1):
            w = shape(n,i)
            freq = transfer(w)
            assert transfer(w[::-1]) == freq
            if n<=6:
                assert spectrum(Poset(cells(w)))==freq
            assert set(freq)==set(range(k,9*n+8))
            assert freq[9*n+7]==2*4**n
            y = list(freq.values())
            s = moments(freq)[0]
            if i:
                j = i-1
                a = mul(*([DET]*j),wave(n-2*i))
                delta = mul(F,a)
                assert sub(prev,y) == delta+[0]*(len(y)-len(delta))
                assert rows[-1]['first']-s == 180224*sum(a)
                assert rows[-1]['low']-y[0] == 224*a[0]
            rows.append(dict(j=i,low=y[0],first=s))
            prev = y
        data['tables'].append(dict(n=n,k=k,rows=rows))
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--n',type=int)
    ap.add_argument('--position',type=int,default=0)
    ap.add_argument('--write',action='store_true')
    cfg = ap.parse_args()
    n,i = cfg.n,cfg.position
    if n is not None:
        if n<1 or not 0<=i<=n//2:
            ap.error('Expected n>=1 and 0<=position<=n//2')
        freq = transfer(shape(n,i))
        print(json.dumps(dict(k=4*n+4,position=i,frequency=freq,first=moments(freq)[0])))
        return
    out = check()
    path = ROOT/'data/crossing.json'
    if cfg.write:
        path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
    assert json.loads(path.read_text(encoding='utf-8'))==out
    count = sum(len(t['rows']) for t in out['tables'])
    print(f"{count} spectra, {count-len(out['tables'])} adjacent differences, k=8..68")


if __name__=='__main__':
    main()
