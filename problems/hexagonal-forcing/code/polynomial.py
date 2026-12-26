"""All coefficients for the forcing polynomial of every extremal chain.
Uses plain integer lists, in ascending order. The exceptional k=1 and k=2
are included. Running without arguments verifies the local transfer matrices
and compares the results to the independent original-graph certificates.
"""
from functools import lru_cache
from pathlib import Path
from collections import Counter
from state import states
from lattice import ROOT,Poset
from chain import unit,H,chain
import json, argparse, gzip

def add(*rows):
    a=[0]*max(map(len,rows))
    for row in rows:
        for i,t in enumerate(row):a[i]+=t
    return a

def mul(a,b):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):c[i+j]+=x*y
    return c

def mono(t):return [0]*t+[1]
def shift(a,n,c=1):return [0]*n+[x*c for x in a] if a else []

def dot(A,B):
    return [[add(*(mul(x,y) for x,y in zip(R,C))) for C in zip(*B)] for R in A]

u1=[1,1]
src=((0,0),(0,1),(1,1))
snk=((1,0),(1,1),(0,1))
F=[[[0,1,3,2],[0,1,1],[0,2]],[[0,0,3,3],[0,1,1],[0,2]],[[0,0,2],[],[]]]
K=[[shift(mul(u1,[6,14,15,6,1]),0,4),shift([1,3,3,1],0,8)],
   [shift(mul(u1,[17,32,36,16,3]),0,2),shift(mul(u1,[3,4,3]),0,4)]]

def start(p):
    u=2**(p-2)
    return [shift(mul([1,2,1],[3*u-1,1]),0,2),shift(u1,0,2*u)]

def big(p):
    u=2**(p-2)
    first=shift(mul(u1,[3*u-1,2*u,1]),p,2)
    alt=shift(mul(u1,[2*u-1,3*u,1]),p,2)
    last=shift(u1,p,2*u)
    right=shift(u1,p-1,2*u)
    return [[first,last,right],[alt,last,right],[last,[],[]]]

@lru_cache(None)
def local(p):
    P=Poset(unit(p));h=3*(p-2)
    Y,Z=([(-2,1),(h+2,-1)] if p!=2 else [(-1,-1),(1,1)])
    l,=[t for t in P.terminals if Y in P.inter[t]]
    r,=[t for t in P.terminals if Z in P.inter[t]]
    assert (l in P.sources)==(p==2) and (r in P.sinks)==(p==2)
    A=[[],[],[]];T=[[[],[],[]] for _ in range(3)]
    left,right=(src,snk) if p==2 else (snk,src)
    for a,m in states(P):
        j=right.index((a>>r&1,m>>r&1))
        d=m.bit_count()-(m>>r&1)
        A[j]=add(A[j],mono(d))
        for i,(b,f) in enumerate(left):
            if b==a>>l&1:T[i][j]=add(T[i][j],mono(d-(m>>l&1)*(1-f)))
    return A,T

def polynomial(k):
    if k<1:raise ValueError('expected positive k')
    if k==1:return [0,2]
    if k==2:return [0,0,8,4]
    n,r=divmod(k-3,4);p=3+r
    a,b=start(p)
    for _ in range(n):
        a,b=dot([[a,b]],K)[0]
    return shift(add(a,mul(b,u1)),k)

def spectrum(k):
    return {i:a for i,a in enumerate(polynomial(k)) if a}

def steps(A,B,v0,v1,n):
    if n==0:return v0
    for _ in range(1,n):
        v0,v1=v1,A*v1-B*v0
    return v1

def counts(k):
    if k<1:raise ValueError('expected positive k')
    if k==1:return 2,2
    if k==2:return 12,8
    n,r=divmod(k-3,4);p=3+r
    return (steps(416,256,2**(p+3),420*2**(p+3),n),
            steps(36,16,2**(p+1)-2,71*2**p-64,n))

def check(write):
    from catalogue import key
    assert local(2)[1]==F
    assert sum(sum(z) for z in local(2)[0])==12
    for p in range(3,11):
        A,T=local(p)
        a,b=start(p)
        assert A==[shift(a,p),shift(b,p),shift(b,p-1)]
        assert T==big(p)
    M=dot(F,big(3))
    for a,b in (([1],[]),([],[1])):
        actual=dot([[shift(a,1),shift(b,1),b]],M)[0]
        x,y=dot([[a,b]],K)[0]
        assert actual==[shift(x,5),shift(y,5),shift(y,4)]
    det=mul(K[0][0],K[1][1])
    assert add(mul(K[0][1],K[1][0]),shift(mul([1,2,1],[1,0,2,0,1]),0,16))==det
    assert add(K[0][0],K[1][1])==shift(mul([1,1],[9,18,18,6,1]),0,4)
    data=[]
    for k in range(1,101):
        n,r=divmod(k-3,4)
        Hs=spectrum(k)
        assert min(Hs)==k and (sum(Hs.values()),Hs[k])==counts(k)
        if k>=3:
            assert max(Hs)==k+3+5*n and Hs[max(Hs)]==2*4**n
            assert len(Hs)==max(Hs)+1-k
        if k<=8:
            book=json.loads(gzip.decompress((ROOT/'data'/f'certificate{k}.json.gz').read_bytes()))
            assert Counter(len(L) for L,_ in book['pins_and_rivals'])==Hs
            expected=Poset(chain(k)).dist() if k<=6 else None
            if expected is not None:assert expected==Hs
            if k>=3:
                import csv,io
                sample=key(chain(k))
                for f in (ROOT/'data'/'optimal').glob(f'k{k}_*.txt.gz'):
                    from lattice import dec
                    names=[(f.name,j) for j,s in enumerate(gzip.decompress(f.read_bytes()).decode().splitlines(),1)
                           if s and key(dec(s))==sample]
                    if names:break
                path=ROOT/'data'/'optimal'/f'spectra{k}.csv.gz'
                y,=[v for v in csv.DictReader(io.StringIO(gzip.decompress(path.read_bytes()).decode()))
                         if (v['file'],int(v['row'])) in names]
                assert {int(i):int(h) for i,h in (t.split('=') for t in y['force_counts'].split())}==Hs
        if k<=24:
            data.append(dict(k=k,h=H(k),total=sum(Hs.values()),minimal=Hs[k],polynomial=Hs))
    text=json.dumps(data,indent=2)+'\n'
    dst=ROOT/'data'/'polynomials.json'
    if write:dst.write_text(text,encoding='utf8')
    else:assert dst.read_text(encoding='utf8')==text
    print('Local transfer, two-dimensional reduction, counts and polynomials through k=100 PASS.')

if __name__=='__main__':
    opt=argparse.ArgumentParser(description=__doc__)
    opt.add_argument('k',type=int,nargs='?')
    opt.add_argument('--write',action='store_true')
    args=opt.parse_args()
    if args.k:print(json.dumps(spectrum(args.k),indent=2))
    else:check(args.write)
