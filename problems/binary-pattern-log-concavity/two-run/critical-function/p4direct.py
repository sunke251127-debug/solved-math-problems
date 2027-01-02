"""Exact smoothed rows i=2..263 or 311 for p=4. The analytic tail starts at t=9h."""
from range354 import Poly,init,base,CAP
from regular import C
from math import comb

def seq(h0,upper,e):
    # Coefficients of L**h W_i. Hold h=h0 until i=h0, then increase h=i.
    # The (i-1)-st previous row for the first diagonal step must be L**(h0-1).
    T=upper*9+1
    if not Poly:
        for i in range(upper):yield None
        return
    n=h0*9+1
    x=[Poly([])]*(n+1)
    y=[Poly([comb(j-1,h0-1) if j>=h0 else 0]) for j in range(n+1)]
    for i in range(h0):
        yield y
        a=Poly([])
        w=[]
        for j in range(n+1):
            if j:a=a+y[j-1]
            if j>=5:a=a-y[j-5]
            v=a
            if e and i==0:v=v+y[j]
            if j>=4:v=v+x[j-4].left_shift(1)
            w.append(v)
        x,y=y,w
    if upper>h0:
        # Generate diagonal separately from the defining short recurrence.
        x=[Poly([])]*(T+1)
        y=[Poly([1])]+[Poly([])]*T
        for i in range(upper):
            if i>=h0:yield y
            if i+1>=upper:break
            w=[Poly([]),y[0] if i==0 and e else Poly([])]
            for j in range(2,T+1):
                v=y[j-2]
                if j>=6:v=v-y[j-6]+x[j-6].left_shift(1)
                if i==0 and e:v=v+y[j-1]-y[j-2]
                w.append(v+2*w[-1]-w[-2])
            x,y=y,w

def check(i,e,Y):
    h=max(i,184)
    slope=i==h
    first=h+i-e
    T=9*h
    if not Poly:
        from regular import single
        return single(4,i,e,h,1,1,slope)
    for t in [first,(first+T)//2,T]:
        assert Y[t]==Poly(base.row(i,h-1,t-1,4,e)),(i,e,h,t)
    d=Poly([])
    total=0
    for t in range(first,T+1):
        l,m,u=Y[t-1:t+2]
        F=m*m-l*u
        assert base_ok(F,i),("LC",i,e,h,t)
        if slope:
            X=t-i
            G=C*(X*m*(m+d)-(X+1)*u*d)-u*m
            assert base_ok(G,i),("slope",i,e,h,t)
        d=d+m
        total+=1+int(slope)
    return total

def base_ok(f,i):
    if f.is_zero():return True
    if min(f)>=0:return True
    return positive_alt(f,i)

def positive_alt(f,i):
    from range131 import positive
    return positive(f,i,False)

def lane(args):
    init()
    e,lo,hi,step=args
    first=max(2,lo)
    assert C==1000 and CAP==354
    total=0
    for i,y in enumerate(seq(184,hi,e)):
        if i<first or (i-first)%step:continue
        total+=check(i,e,y)
        if (i-first)%(10*step)==0:print("progress",e,lo,i,total,flush=True)
    print("PASS direct",e,lo,hi,step,total,flush=True)
    return total

def run(jobs=1):
    task=[]
    for e,hi in [(0,264),(1,312)]:
        task.append((e,2,184,1))
        n=2+e
        task.extend((e,184+j,hi,n) for j in range(n))
    assert sorted((e,i) for e,a,b,c in task for i in range(a,b,c))==[(e,i) for e,h in enumerate([264,312]) for i in range(2,h)]
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    if jobs>1:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=jobs) as pool:return sum(pool.map(lane,task))
    return sum(map(lane,task))
if __name__=="__main__":
    import sys
    if not __debug__:raise SystemExit("use assertions")
    print("PASS p4 p=4 smoothed rows",run(int(sys.argv[1]) if len(sys.argv)>1 else 1))
