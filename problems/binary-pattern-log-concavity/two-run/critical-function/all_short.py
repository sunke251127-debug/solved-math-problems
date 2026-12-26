"""Even marked rows and literal finite checks of the all-activity bound, for p=2,3."""
from math import comb, prod
from fractions import Fraction as Q
from last_space import deltas, directions
from last_value import solve as evaluate_last
def falling(x,i):
    return prod(x-j for j in range(i))
def rows(p,r,m,t):
    h=2*m-1-r
    M=t+h-1
    def F(a,w):
        return falling(t-1,a-1)*falling(M-a+w,2*p-a+w)*prod(h+i for i in range(w,3))
    y=sum(F(i+1,1) for i in range(p+1))
    num=F(p+3,3)
    ell=sum(F(3+i,2) for i in range(p))
    A=sum(F(4+i+j,2) for i in range(p) for j in range(p))
    return y,num,ell,A
def raw(p,r,m,t):
    h=2*m-1-r
    def F(a,w):
        return comb(t-a+h+w-1,t-a) if t>=a else 0
    Y=sum(F(i+1,1) for i in range(p+1))
    U=sum(F(3+i+j,2) for i in range(p) for j in range(p+1))
    V=F(p+2,2)
    T=2*sum(F(p+4+i,3) for i in range(p))+F(p+3,3)
    ell=sum(F(3+i,2) for i in range(p))
    return 2*U*V-Y*T,(Y,F(p+3,3),ell,U-ell)
def difference(p,r,m,t):
    y,num,ell,A=rows(p,r,m,t)
    h=2*m-1-r
    M=t+h-1
    base=comb(M,h)
    C=falling(M,2*p)*(h+1)*(h+2)
    assert C>0
    assert all(a*base==b*C for a,b in zip((y,num,ell,A),raw(p,r,m,t)[1]))
    return (m*(2*ell+(m+1)*A))**2-(2*m+1-r)*(2*m+3-2*r)*p*p*y*num
def test(p,r):
    for t in range(p+2,2*p+3):assert raw(p,r,1,t)[0]>0
    low=list(deltas([raw(p,r,1,t)[0] for t in range(2*p+3,2*p+8)]))
    assert low[0]>0 and min(low)>=0
    sz=4*p+9
    xx=[[difference(p,r,m,t) for t in range(p+3,p+3+sz)] for m in range(2,2+sz)]
    tt=[list(deltas(v)) for v in xx]
    vals=[list(deltas(v)) for v in zip(*tt)]
    assert min(map(min,vals))>=0 and xx[0][0]>0
    print("p rho",p,r,"m=1 differences",low,"m>=2",sz*sz,"minimum",min(map(min,vals)))
    return sz*sz
def literal(p,n,A,B):
    base,extra=A,B
    for bits in range(1,1<<n,2):
        w=format(bits,'0'+str(n)+'b')
        a=sum(w.startswith(base,i) for i in range(n))
        b=sum(w.startswith(extra,i) for i in range(n))
        yield a+b,b
def samples(ps=(2,3)):
    count=0
    for p in ps:
        for a in range(1,p+2):
            for i,(e,r,d) in enumerate(directions):
                extra=('0' if i in (0,2) else '1')*a+('1' if i in (0,2) else '0')*(p+2-a)
                base='10' if i in (0,3) else '01'
                for n in range(3,14):
                    pairs=list(literal(p,n,base,extra))
                    for z in [Q(1,4),1,7,32,101,10007]:
                        v=[0]*(n*2+2)
                        for j,h in pairs:v[j]+=z**h
                        for k,b in enumerate(v):
                            if not k or not b:continue
                            c=evaluate_last(p,k)
                            assert (k+1)*(v[k-1]*v[k+1]-b*b)<z*b*b*c.rate
                            count+=1
    return count
if __name__=='__main__':
    if not __debug__:raise SystemExit("requires assertions")
    print("PASS mixed differences",sum(test(p,r) for p in [2,3] for r in [0,1]))
    print("PASS literal (p, split, direction, n, z, k) checks",samples())
