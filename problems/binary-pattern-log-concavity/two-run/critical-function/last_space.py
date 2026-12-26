"""Leading negative slopes when a finite length limits the activity degree."""
from fractions import Fraction as Q
from math import comb
from itertools import product
directions=((1,1,0),(1,0,0),(0,0,0),(0,0,1))
def formula(p,k,m,i,u):
    e,r,s=directions[i];q=k+r-2*m
    assert m>=0 and q>=3
    t=k+s+q
    N=q+m;b=p-4+u
    def phi(q,m,t,x):
        return Q(q*t+(q+m)*x,(q+m)*(t+x)) if e else Q(1)
    c=Q((k+1)*q*(q-1)*(q-2)*(N+1)*(t-3)**u*b*(b-1),
        (m+1)*N*(N-1)*(q+1)*(t+1)*(t+2)*comb(t+b,b))
    center = phi(q,m,t,b)
    assert center > 0
    return Q(c*phi(q-3,m+1,t-4,u)*phi(q+1,m,t+2,b-2), center**2)
def raw(p,k,m,i,u):
    e,r,s=directions[i];r+=k;s+=k
    n=r+s+(p-2)*m+p-4+u
    def coeff(j,l):
        ans=0
        for h in range(e+1):
            a=r+j-h
            if 2*l>a:continue
            N=n-e-p*l
            if N<0:continue
            ans+=comb(a-l,l)*sum((-1)**d*comb(a-2*l,d)*comb(N-p*d,a-2*l+s+j)
                                  for d in range(min(a-2*l,N//p)+1))
        return ans
    assert coeff(0,m+1)==coeff(1,m+1)==coeff(-1,m+2)==0
    return Q((k+1)*coeff(-1,m+1)*coeff(1,m),coeff(0,m)**2)
def upper(p,u,q,m):
    N=q+m;t=2*N-1;k=q+2*m;b=p-4+u
    return ((k+1)*q*(q-1)*(q-2)*(N+1)*(t-3)**u*b*(b-1),
            (m+1)*N*(N-1)*(q+1)*(t+1)*(t+2)*comb(t+b,b))
def flat(p,k):
    b=p-3
    return (k+1)*(k-2)*(2*k-3)*b*(b-1),(2*k+1)*(2*k+2)*comb(2*k+b,b)
def polynomial(q,m,mode):
    if mode[0]=='ref':
        _,p,u=mode
        a,b=upper(p,u,q,m)
        return 4*b-p*p*(q+2*m+3)*a
    a,b=upper(5,1,q,m)
    c,d=flat(5,q+2*m-mode[1])
    return c*b-a*d
def deltas(v):
    while v:
        yield v[0]
        v=[b-a for a,b in zip(v,v[1:])]
def two(mode):
    A=[[polynomial(q,m,mode) for q in range(3,21)] for m in range(1,19)]
    rows=[list(deltas(u)) for u in A]
    D=[list(deltas(col)) for col in zip(*rows)]
    assert min(sum(D,[]))>=0 and D[0][0]>0
    print("PASS mixed differences",mode,"constant",D[0][0],"nonzero",sum(bool(n) for n in sum(D,[])))
def main():
    for mode in [('ref',6,0),('ref',7,0),('ref',6,1),('flat',0),('flat',1)]:two(mode)
    assert min(deltas([(b+3)**2*(b-1)*(b+8)-(b+4)**2*(b+1)**2 for b in range(3,9)]))>=0
    count=0
    for p,k,i,u in product(range(5,17),range(2,23),range(4),range(2)):
        if p==5 and u==0:continue
        for m in range((k+directions[i][1]-3)//2+1):
            c=formula(p,k,m,i,u)
            assert c==raw(p,k,m,i,u)
            if m:assert c<=Q(*upper(p,u,k+directions[i][1]-2*m,m))
            count+=1
    print("PASS activity-degree leading coefficient checks",count)
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main()
