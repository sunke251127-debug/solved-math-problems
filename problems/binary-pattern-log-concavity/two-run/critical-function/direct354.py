"""Smoothed rows outside the order-ideal blocks for p>=5."""
from range354 import CAP,init,start,Poly,base,positive,CUTOFF
from order354 import params
from regular import single,C
from math import comb

def job(p):
    init()
    H,B,a=params(p)
    r0=start(p)
    h0=r0-1
    end=2*(H+B+1)
    total=0
    if not Poly:
        for e in (0,1):
            for i in range(2,end if e else 2*H):
                total+=single(p,i,e,max(i,h0),a,100,i>=h0)
    else:
        for e in (0,1):
            high=end if e else 2*H
            # Coefficients [x^t] W_i L^h for required h=max(i,h0).
            # Rows with moving exponent are formed directly by inclusion-exclusion.
            n=high*p+2*h0+4
            x=[Poly([])]*(n+1)
            y=[Poly([comb(j-1,h0-1) if j>=h0 else 0]) for j in range(n+1)]
            for i in range(high):
                h=max(i,h0)
                first=p*i+2
                if i>=2:
                    if i>h0:
                        y=[Poly([])]+[Poly(base.row(i,h-1,t-1,p,e)) for t in range(1,first+2*h+2)]
                    for t in [h+i-e,first,first+2*h+1]:
                        assert y[t]==Poly(base.row(i,h-1,t-1,p,e))
                    d=Poly([])
                    vec=[[] for _ in range(1+int(i>=h0))]
                    for t in range(1,first+2*h+1):
                        u,b,w=y[t-1:t+2]
                        vec[0].append(b*b-u*w)
                        if i>=h0:
                            q=100*t-a*i
                            vec[1].append(C*(q*b*(b+d)-(q+100)*w*d)-100*w*b)
                        d=d+b
                    for j,v in enumerate(vec):
                        total+=len(v)
                        for t,F in enumerate(v[:first-1]):
                            assert positive(F,i,False),(p,i,e,j,t+1)
                        D=v[first-1:]
                        assert len(D)==2*h+1
                        while D:
                            assert positive(D[0],i,False),("tail",p,i,e,j,len(D))
                            D=[z-w for w,z in zip(D,D[1:])]
                if i<h0:
                    w=[]
                    s=Poly([])
                    for t in range(n+1):
                        if t:s=s+y[t-1]
                        if t>p:s=s-y[t-p-1]
                        z=s
                        if not i and e:z=z+y[t]
                        if t>=p:z=z+x[t-p].left_shift(1)
                        w.append(z)
                    x,y=y,w
    base.choose.cache_clear()
    print("PASS",p,H,B,a,"rows end",end-1,"entries",total,flush=True)
    return total
if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor
    import sys
    if not __debug__:raise SystemExit("use assertions")
    assert C==1000 and CAP==354
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        print("PASS all direct p>=5",sum(pool.map(job,range(5,CUTOFF))))
