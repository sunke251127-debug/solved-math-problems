"""Extremal chain coordinates and independent local validation of every join.
Usage: python code/chain.py 7 --extra 0 --file case.json
Uses no external packages. With --spectrum, enumerate all order-preserving assignments.
"""
import argparse
import json
from lattice import *

def H(k):
    if k < 1:raise ValueError("positive k required")
    return {1:1,2:13}.get(k,(35*k-14)//4)

def unit(p):
    assert p>=2
    L=3*(p-2)
    S={(i,0) for i in range(L+1)}
    S|={(-2,1),(-2,2),(-1,1),(L+1,1),(L,2),(L,1),
        (-1,-1),(0,-2),(0,-1),(L+2,-1),(L+2,-2),(L+1,-1)}
    for a in range(1,L,3):
        S|={(a,1),(a-1,2),(a,2),(a+1,-1),(a+1,-2),(a+2,-2)}
    assert len(S)==9*p-5
    return S

def tiles(k,extra=0):
    assert k>0 and extra>=0
    if k==1:return [(1,{(q,0) for q in range(extra+1)})]
    def ext(S):return S|{(-2,3+i) for i in range(extra)}
    if k==2:return [(2,ext(unit(2)))]
    n,r=divmod(k-3,4)
    out=[]
    x=y=0
    for j in range(n+1):
        p=3+(r if j==0 else 0)
        L=3*(p-2)
        Z={(x+q,y+b) for q,b in unit(p)}
        out.append((p,ext(Z) if j==0 else Z))
        if j<n:
            out.append((2,{(x+L+5+b,y-1+q) for q,b in unit(2)}))
            x+=L+10
            y-=2
    return out

def chain(k,extra=0):
    S=set()
    prev=set()
    for p,A in tiles(k,extra):
        assert A.isdisjoint(S)
        if S:
            links=[(u,v) for u in A for v in (near(u)&S)]
            assert len(links)==1 and links[0][1] in prev
        S|=A
        prev=A
    assert len(S)==H(k)+extra and valid(S)
    return S

def verify(k,extra=0,spectrum=False):
    S=chain(k,extra)
    P=Poset(S)
    assert len(P.sources)==len(P.sinks)==k
    d={'k':k,'extra':extra,'cells':enc(S),'h':len(S),'vertices':len(P.g),
       'blocks':P.n,'sources':len(P.sources),'sinks':len(P.sinks)}
    if k>1:
        w=P.profile()
        assert all(t[0]>=sum(t[1:]) for t in w['parts'])
        assert all(y==0 and x==q and 2*z+10==3*q for q,z,x,y in w['units'])
        d['decomposition']=w
    if spectrum:
        hist=P.dist()
        assert min(hist)==k
        d.update(force=hist, max_sets=sum(hist.values()))
    return d

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int)
    parser.add_argument("--extra",type=int,default=0)
    parser.add_argument("--spectrum",action='store_true')
    parser.add_argument("--file",type=Path)
    args=parser.parse_args()
    result=verify(args.k,args.extra,args.spectrum)
    txt=json.dumps(result,ensure_ascii=False,indent=2)
    if args.file:args.file.write_text(txt+'\n',encoding='utf-8')
    else:print(txt)
