"""Integer low-column certificates up to weight 131.
Optional accelerator: python-flint. With only the standard library the
same checks use direct inclusion-exclusion and slower Python integers.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import comb
from itertools import accumulate
import finite as base
try:
    from flint import fmpz_poly as Poly
except ImportError:
    Poly=None

CAP=131
R0=[0,0,0,131,91,69,55,47,39,35,31,29,25,23,23,21,19,19,17,17,15,15,15,15,13,13,13,13,13]+[11]*9
EXCEPT={(5,4,5,0,11),(5,4,4,0,10),(5,4,3,1,8),(6,4,4,0,11),(6,4,3,1,9)}
LEAD=[12709329141645,33326685304758,38849751795942,26541402860412,11795404208094,
      3578904383940,757067465196,111991624812,11431414008,776087568,32134320,641520,1152,-64]
def start(p):
    assert p>=3
    return R0[p] if p<len(R0) else 9
def init():
    base.CAP=CAP
    base.basis.cache_clear()

def positive(a,d,strict):
    if Poly:
        if a.is_zero():return not strict
        assert a.degree()<=d
        if strict and (a[0]<=0 or a(CAP)<=0):return False
        if min(a)>=0:return True
        # (1+x)^d a(CAP/(1+x))
        t=a(Poly([0,CAP]))
        c=t.coeffs()
        return min(Poly([0]*(d+1-len(c))+c[::-1])(Poly([1,1])))>=0
    return base.sign(a) and (not strict or (a[0]>0 and base.horner(a,CAP)>0))

def rows(p,e,sh,d,R):
    c=1+d-sh
    T=p*(R+1)+2*(R+1)+4
    x=[Poly([])]*(T+1)
    y=[Poly([int(i==0) if not c else (comb(i-1,c-1) if i>=c else 0)]) for i in range(T+1)]
    yield y
    for h in range(R):
        w=[Poly([]),y[0] if h==0 and e else Poly([])]
        for t in range(2,T+1):
            v=y[t-2]
            if t>=p+2:v=v-y[t-p-2]+x[t-p-2].left_shift(1)
            if h==0 and e:v=v+y[t-1]-y[t-2]
            w.append(v+2*w[-1]-w[-2])
        yield w
        x,y=y,w

def direct(p,r,s,e):
    lo=r+s-e
    end=max(lo,p*(r+1))
    a=[base.residual(r,s,n,p,e) for n in range(lo,end+2*s+1)]
    return a[:end-lo],base.transform(a[end-lo:])

def fast(p,r,s,e,a,b,c):
    lo=r+s-e
    end=max(lo,p*(r+1))
    l,m=base.factors(r,p,e)
    l=Poly(l)*s
    m=Poly(m)*(s+1)
    vals=[l*(b[t]*b[t])-m*(a[t]*c[t]) for t in range(lo+1,end+2*s+2)]
    for n in [lo,end,end+2*s]:
        assert vals[n-lo]==Poly(base.residual(r,s,n,p,e)),(p,r,s,e,n)
    v=vals[end-lo:]
    coeff=[]
    while v:
        coeff.append(v[0])
        v=[y-x for x,y in zip(v,v[1:])]
    return vals[:end-lo],coeff

def fixed(p,sh,d,e,lower,upper):
    r0=start(p)
    lower=max(lower,1+sh,1 if p<=6 else 9)
    upper=min(upper,r0-1)
    total=0
    if upper<lower:return 0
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
            if key in EXCEPT:
                k=r-sh
                x,y,z=[base.row(r+j,s+j,key[-1],p,e) for j in [-1,0,1]]
                co=[k*w-(k+1)*t for w,t in zip(base.poly(y,y),base.poly(x,z)+[0,0])]
                assert len(base.poly(y,y))>=len(base.poly(x,z))
                assert base.sign(co) and min(co[0],base.horner(co,CAP))>0
                print("G>1",key,flush=True)
            else:assert positive(v,2*r-1,True),('point',key)
        for h,v in enumerate(tail):
            if (p,r,s,e,h)==(3,7,8,0,15):
                assert list(v)==[57915*x for x in LEAD]
            else:assert positive(v,2*r-1,h==0),('tail',p,r,s,e,h)
        total+=2*r*(len(raw)+len(tail))
        if r%20==0:print("progress",p,r,s,e,flush=True)
    print("fixed",p,sh,d,e,lower,upper,total,flush=True)
    return total

def worker(args):
    init()
    p,index,lo,hi=args
    e,sh,d=base.CASES[index]
    return fixed(p,sh,d,e,lo,hi)

def run(jobs=1):
    assert len(R0)==38 and start(37)==11 and start(38)==9
    points=[(p,i,1,start(p)-1) for p in range(3,len(R0)) for i in range(4)]
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    if jobs>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            n=sum(pool.map(worker,points))
    else:n=sum(map(worker,points))
    print("PASS all fixed rows",n)
if __name__=="__main__":
    from sys import argv
    if not __debug__:raise SystemExit('use assertions')
    run(int(argv[1]) if len(argv)>1 else 1)
