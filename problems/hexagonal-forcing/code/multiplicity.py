"""Explicit exponentially large families of optimal systems with parallel seams."""
from lattice import *
from chain import chain,unit,H
from glue import orient,shift
from splice import pieces
from trees import available
from state import states
from catalogue import key
from cuts import certificate
from functools import lru_cache
from math import comb
from itertools import product
import json,argparse

def anchor(S):
    a,b=min(S)
    return shift(S,(-a,-b))

def reverse(S):
    return anchor(orient(S,3))

def part(S):
    P=Poset(S)
    u=next((t for t in P.sinks if min(S) in P.inter[t]),None)
    v=next((t for t in P.sources if max(S) in P.inter[t]),None)
    return None if u is None or v is None else (u,v)

def eligible(X,p):
    # Test just the two designated ports. Each tuple lists a normalized
    # orientation and the IDs in the unrotated piece.
    if X.mini!=p:return
    for rot in range(6):
        for mirror in (0,1):
            S=orient(X.S,rot,mirror)
            lo=hi=None
            for t,w in X.sign.items():
                L=orient(w.cap(),rot,mirror)
                if min(S) in L:lo=t
                if max(S) in L:hi=t
            if lo is None or hi is None or lo==hi:continue
            if (X.sign[lo].i+rot)%2 or (X.sign[hi].i+rot)%2==0:continue
            mask=sum(1<<t for t in (lo,hi))
            src=sum(1<<t for t in X.ends if X.sign[t].i%2)
            val=min((m&~(mask&(a^src))).bit_count() for a,m in X.rows)
            if val==p:yield anchor(S),lo,hi,val

@lru_cache(None)
def wide(p):
    A=set()
    for X in available(2*p,p):
        for S,i,j,v in eligible(X,p):A.add(S)
    assert A and {reverse(S) for S in A}==A
    for S in A:
        P=Poset(S);u,w=part(S)
        R=(1<<u)|(1<<w)
        up=1<<w
        assert len(P.sources)==len(P.sinks)==p
        assert min((m&~(R&(a^up))).bit_count() for a,m in states(P))==p
        assert len(P.other)==1
    assert set(narrow(p))<=A
    return tuple(sorted(A,key=sorted))

@lru_cache(None)
def narrow(p):
    Z=unit(p)
    T=(anchor(Z),anchor(orient(Z,1,1)))
    assert len(set(T))==2 and all(reverse(x)==x for x in T)
    return T

def bridge():return anchor(orient(unit(2),0,1))

def lay(seq):
    C=frozenset()
    for j,U in enumerate(seq):
        for Q in ([bridge(),U] if j else [U]):
            if C:
                a,b=max(C)
                Q=shift(Q,(a+1,b))
                assert sum(len(near(u)&C) for u in Q)==1
            C|=Q
    return C

def poly(A,B):
    return [sum(A[j]*B[i-j] for j in range(i+1)) for i in range(4)]

def power(A,n):
    R=[1,0,0,0]
    while n:
        if n&1:R=poly(R,A)
        A=poly(A,A);n//=2
    return R

def families(k,W,S):
    n,r=divmod(k-3,4);d=n+1
    assert n>=1
    raw=power(W,d)[r]
    F=power([W[0],0,W[1],0],d//2)
    pal=(poly(F,S) if d%2 else F)[r]
    assert not (raw+pal)%2
    return (raw+pal)//2

def exact_small(k,options):
    from trees import weak
    n,r=divmod(k-3,4);d=n+1
    shapes=set()
    for E in weak(r,d):
        for seq in product(*(options(3+e) for e in E)):
            S=lay(seq)
            assert len(S)==H(k)
            shapes.add(key(S))
    assert key(chain(k)) in shapes
    return shapes

def report(write=False):
    out={}
    for p in range(3,7):
        A=wide(p)
        out[p]=dict(total=len(A),symmetric=sum(reverse(U)==U for U in A),
                    list=[enc(U) for U in A])
        print('p',p,'choices',len(A),'fixed',out[p]['symmetric'],flush=True)
    W=[X['total'] for X in out.values()]
    T=[X['symmetric'] for X in out.values()]
    count={}
    for k in range(7,24):
        n,r=divmod(k-3,4)
        a=families(k,[2]*4,[2]*4)
        b=families(k,W,T)
        assert a>=2**n*comb(r+n,n) and b>=a
        if k<=16:assert len(exact_small(k,narrow))==a
        if k<=12:
            B=exact_small(k,wide)
            assert len(B)==b
            for arg in (min(B),max(B)):
                R=Poset(frozenset(zip(arg[0::2],arg[1::2])))
                assert certificate(R)['passes'] and len(R.sources)==k
        print('k',k,'two directions',a,'expanded',b,flush=True)
        count[k]=[a,b]
    txt=json.dumps(dict(W=W,symmetry=T,total=count,units=out),indent=2)+'\n'
    dest=ROOT/'data'/'families.json'
    if write:dest.write_text(txt,encoding='utf8')
    else:assert txt==dest.read_text(encoding='utf8')

if __name__=='__main__':
    opt=argparse.ArgumentParser(description=__doc__)
    opt.add_argument('--write',action='store_true')
    report(opt.parse_args().write)
