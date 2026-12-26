"""Exact fixed and diagonal smoothed rows at cap 841. Two independent count formulas."""
from math import comb
from concurrent.futures import ProcessPoolExecutor
from sys import argv
from params841 import CAP,CUTOFF,core,params,start,init
from range131 import Poly,base,positive
from regular import C

def scan(p,e,h0,end):
    # Return [x^t] W_i L^max(i,h0), enough extra entries for the tail differences.
    if not Poly:
        for i in range(end):yield None
        return
    last=min(h0,end-1)
    T=p*last+2*h0+4
    x=[Poly([])]*(T+1)
    y=[Poly([comb(j-1,h0-1) if j>=h0 else 0]) for j in range(T+1)]
    for i in range(last+1):
        yield y
        if i==last:break
        s=Poly([])
        w=[]
        for j in range(T+1):
            if j:s=s+y[j-1]
            if j>p:s=s-y[j-p-1]
            v=s
            if e and i==0:v=v+y[j]
            if j>=p:v=v+x[j-p].left_shift(1)
            w.append(v)
        x,y=y,w
    if end<=h0+1:return
    # For the diagonal i>h0 use the variable exponent recurrence.
    T=(p+2)*(end-1)+4
    x=[Poly([])]*(T+1)
    y=[Poly([1])]+[Poly([])]*T
    for i in range(end):
        if i>h0:yield y
        if i+1==end:break
        w=[Poly([]),y[0] if i==0 and e else Poly([])]
        for j in range(2,T+1):
            v=y[j-2]
            if j>=p+2:v=v-y[j-p-2]+x[j-p-2].left_shift(1)
            if i==0 and e:v=v+y[j-1]-y[j-2]
            w.append(v+2*w[-1]-w[-2])
        x,y=y,w

def check(p,e,i,h,a,vec):
    first=p*i+2
    if not Poly:
        from regular import single
        return single(p,i,e,h,a,100,i==h)
    for j in (h+i-e,first,first+2*h+1):
        assert vec[j]==Poly(base.row(i,h-1,j-1,p,e)),(p,e,i,h,j)
    d=Poly([])
    out=[[] for _ in range(1+int(i==h))]
    for t in range(1,first+2*h+1):
        l,b,u=vec[t-1:t+2]
        out[0].append(b*b-l*u)
        if i==h:
            X=100*t-a*i
            out[1].append(C*(X*b*(b+d)-(X+100)*u*d)-100*u*b)
        d=d+b
    for j,v in enumerate(out):
        for t,f in enumerate(v[:first-1]):
            assert positive(f,i,False),("short",p,e,i,h,j,t+1)
        u=v[first-1:]
        assert len(u)==2*h+1
        while u:
            assert positive(u[0],i,False),("tail",p,e,i,h,j,len(u))
            u=[y-x for x,y in zip(u,u[1:])]
    return sum(map(len,out))
def job(p):
    init()
    H,B,a=params(p)
    h0=start(p)-1
    assert C==1000 and core.CAP==CAP==841
    tot=0
    for e in [0,1]:
        end=2*(H+B*e)
        last=-1
        for i,w in enumerate(scan(p,e,h0,end)):
            last=i
            if i>=2:tot+=check(p,e,i,max(h0,i),a,w)
        assert last==end-1
    base.choose.cache_clear()
    print("pass",p,H,B,a,tot,flush=True)
    return tot
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    ps=list(map(int,argv[2:])) if len(argv)>2 else list(range(7,CUTOFF))
    with ProcessPoolExecutor(max_workers=int(argv[1]) if len(argv)>1 else 1) as pool:
        print("PASS direct 841",len(ps),sum(pool.map(job,ps)))
