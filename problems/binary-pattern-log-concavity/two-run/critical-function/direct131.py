"""Direct smoothed rows for p=4. Optional accelerator shared with range131."""
from math import comb
from range131 import Poly,init,start,rows,positive,base
from regular import C,single

def early(e,h,p=4):
    T=p*h+2*h+5
    x=[Poly([])]*(T+1)
    y=[Poly([comb(i-1,h-1) if i>=h else 0]) for i in range(T+1)]
    for r in range(h):
        yield y
        w=[]
        for i in range(T+1):
            v=sum(y[max(0,i-p):i],Poly([]))
            if r==0 and e:v=v+y[i]
            if i>=p:v+=x[i-p].left_shift(1)
            w.append(v)
        x,y=y,w

def fast(y,i,e,h,slope,p=4):
    b=p*i+2
    for t in (b,b+2*h,2*i+1+h):
        assert y[t]==Poly(base.row(i,h-1,t-1,p,e))
    d=Poly([])
    forms=[[] for j in range(1+int(slope))]
    for t in range(1,b+2*h+1):
        l,m,u=y[t-1:t+2]
        forms[0].append(m*m-l*u)
        if slope:
            X=t-i
            forms[1].append(C*(X*m*(m+d)-(X+1)*u*d)-u*m)
        d=d+m
    for j,F in enumerate(forms):
        for t,a in enumerate(F[:b-1]):assert positive(a,i,False),("point",i,e,h,j,t+1)
        v=F[b-1:]
        assert len(v)==2*h+1
        while v:
            assert positive(v[0],i,False),("tail",i,e,h,j,2*h+1-len(v))
            v=[z-x for x,z in zip(v,v[1:])]
    return sum(map(len,forms))

def verify(e):
    init()
    h=start(4)-1
    assert h==90 and C==1000
    total=0
    end=2*(72+24*e)
    if Poly:
        a=early(e,h)
        b=rows(4,e,1,0,end)
        for i in range(end):
            y=next(b)
            if i<h:y=next(a)
            if i>=2:total+=fast(y,i,e,max(h,i),i>=h)
            if i%20==19:print("rows",e,i,total,flush=True)
    else:
        for i in range(2,end):
            total+=single(4,i,e,max(h,i),1,1,i>=h)
            if i%20==19:print("rows",e,i,total,flush=True)
    print("PASS direct p4",e,2,end-1,total,flush=True)
    return total
if __name__=="__main__":
    import sys
    if not __debug__:raise SystemExit("use assertions")
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    if len(sys.argv)>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=2) as pool:total=sum(pool.map(verify,[1,0]))
    else:total=verify(1)+verify(0)
    print("PASS all",total)
