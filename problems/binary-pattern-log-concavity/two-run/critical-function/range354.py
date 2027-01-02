"""Finite low-row certificate for unbounded p>=4 and z<=354.
See 02-fourth.md. Optional python-flint acceleration as in range131.py.
"""
from math import comb
from fractions import Fraction as Q
from itertools import zip_longest
import range131 as small
from range131 import base,Poly,positive,rows,fast,direct
CAP=354
CUTOFF=180
R0=[0,0,0,0,157,119,95,79,69,61,53,49,43,41,37,35,33,31,29,27,25,25,23,23,21,21,21,19,19,19,19,17,17,17,17,15,15,15,15,15,15,15,13,13,13,13,13,13,13,13,13]+[11]*49
def start(p):
    assert p>=4
    return R0[p] if p<len(R0) else 9
def init():
    small.CAP=CAP
    small.init()
E4=[-27021597764222976,-39969446692913152,-26177172834091008,-9998958742994944,-2469777993891840,
    -413399192174592,-47782584909824,-3814568493056,-206976319488,-7370506240,-160563200,-1754880,-2400,25]
E5=[-85534667968750,-40562255859375,-7426601562500,-656403125000,-28357375000,-513387500,-1555600,13472]
SHORT5={
    6:(28,E5),
    7:(1800,[-2680664062500,-1273291015625,-233742187500,-20756875000,-905650000,-16872500,-65680,368]),
    8:(675,[-10062103271484375,-6396105957031250,-1678603027343750,-234733085937500,-18810020703125,
            -861795468750,-21029518750,-220677500,-218575,3682])
}
CENTERS={
  7:(4,4,0,12,"141.08990295711708586127"),
  8:(4,4,0,14,"165.09464980049226417121"),
  9:(4,3,1,13,"190.42640836045792362460"),
  10:(4,3,1,14,"223.96231314043484729825"),
  11:(4,3,1,16,"260.96260464415972078109"),
  12:(4,3,1,17,"289.09482416165088335210"),
  13:(4,3,1,18,"329.67571700431837567389")
}
def margin(p,r,s,e,n,P):
    k=min(r,s)
    j=k+1-k%2
    M=base.mass(j,P,0)
    C=base.poly(M,M)
    assert len(C)==j
    a,b,c=[base.row(r+i,s+i,n,p,e) for i in [-1,0,1]]
    L=base.poly([((k+1)*(j+2)-(j+1))*v for v in C]+[(j+1)**2],base.poly(b,b))
    H=base.poly([(j+2)*(k+1)*v for v in C],base.poly(a,c))
    return [l-t for l,t in zip_longest(L,H,fillvalue=0)]
def strict(poly,b):
    d=len(poly)-1
    return poly[0]>0 and base.horner(poly,b)>0 and all(
        sum(x*comb(d-i,j-i)*b**i for i,x in enumerate(poly[:j+1]))>=0 for j in range(d+1))
def root(a,x):
    u=Q(x)
    assert base.horner(a,u)>0>base.horner(a,u+Q(1,10**20)),(u,base.horner(a,u))
    v=[t>0 for t in a if t]
    assert v[0] and not v[-1] and sum(x!=y for x,y in zip(v,v[1:]))==1
def exception(key):
    p,r,s,e,n=key
    assert 5<=p<=13,key
    if p>=7:
        v=base.residual(r,s,n,p,e)
        i,j,l,N,x=CENTERS[p]
        if key==(p,i,j,l,N):root(v,x)
        else:assert strict(v,int(Q(x))+1),('earlier',key)
    assert strict(margin(*key,(4 if p==5 else p)),354),('odd',key)
    if p==5:
        f=margin(*key,5)
        if r in SHORT5 and key==(5,r,r,0,2*r+2):
            scale,pol=SHORT5[r]
            w=[-scale*x for x in pol]
            assert f==w+[0]*(len(f)-len(w))
        else:assert strict(f,354),('P5',key)

def fixed(p,sh,d,e):
    lower=max(1+sh,1 if p<14 else 9)
    upper=start(p)-1
    total=0
    ex=[]
    if upper<lower:return 0,ex
    if Poly:
        it=rows(p,e,sh,d,upper+1)
        for i in range(lower-1):next(it)
        a,b=next(it),next(it)
    for r in range(lower,upper+1):
        s=r-sh+d
        if Poly:
            c=next(it)
            raw,tail=fast(p,r,s,e,a,b,c)
            a,b=b,c
        else:raw,tail=direct(p,r,s,e)
        assert len(tail)==2*s+1 and not any(tail[-1])
        for h,v in enumerate(raw):
            key=p,r,s,e,h+r+s-e
            if not positive(v,2*r-1,True):
                exception(key)
                ex.append(key)
        for h,v in enumerate(tail):
            if (p,r,s,e,h)==(4,9,10,0,19):
                w=base.poly([256,48,1],base.poly([256,80,5],E4))
                assert list(v)==[-1478048*x for x in w]
            else:assert positive(v,2*r-1,h==0),('tail',p,r,s,e,h)
        total+=2*r*(len(raw)+len(tail))
        if r%40==0:print("progress",p,r,s,e,flush=True)
    print("fixed",p,sh,d,e,lower,upper,total,len(ex),flush=True)
    return total,ex

def worker(args):
    init()
    p,index=args
    e,sh,d=base.CASES[index]
    return fixed(p,sh,d,e)
def run(jobs=1):
    assert len(R0)==100
    assert all(start(p)==9 for p in range(len(R0),CUTOFF))
    points=[(p,i) for p in range(4,len(R0)) for i in range(4)]
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    if jobs>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results=list(pool.map(worker,points))
    else:results=list(map(worker,points))
    n=sum(x for x,v in results)
    ex=sorted(t for x,v in results for t in v)
    for k in SHORT5:assert (5,k,k,0,2*k+2) in ex
    for p,(i,j,e,N,x) in CENTERS.items():assert (p,i,j,e,N) in ex
    for p in range(5,14):print("exceptions",p,sum(t[0]==p for t in ex))
    print("PASS all fixed rows",n,"separate comparisons",len(ex))

if __name__=="__main__":
    from sys import argv
    if not __debug__:raise SystemExit('use assertions')
    run(int(argv[1]) if len(argv)>1 else 1)
