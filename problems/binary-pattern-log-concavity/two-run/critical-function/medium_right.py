"""No return of the end-point inequalities on the whole right half-line."""
from fractions import Fraction as Q
from itertools import accumulate
import edge_jet as e
from medium_shape import weights
from medium_jet import P,U,L,D,M,S
def density():
    h=Q(1203,100);e=Q(8923,10000)
    x=1-h/P
    m=10**24
    def down(x):return Q((x*m)//1,m)
    def up(x):return -down(-x)
    def pw(n):
        if not n:return Q(1),Q(1)
        a,b=pw(n//2)
        c=x if n%2 else 1
        return down(a*a*c),up(b*b*c)
    l,r=pw(P)
    assert 0<l<r<1
    ymin=l/(1-l)**2
    ymax=r/(1-r)**2
    a=1-h*l/(1-l)
    b=h/2-a
    assert b>0 and a>0
    M=1+e*a+(1-e)*h/2
    N=x+e*(x-h*h*ymax)+b*b*e*(1-e*e)
    lam=(1-e*e)*x*x/(4*e*e*h*h*ymin)
    assert M>0 and M*M-N<-Q(1,2000) and lam<76
    print("PASS density at",P,"lambda < 76, deficit > 1/2000")


def make(column=116):
    e.D=D;e.V=D//P;e.R=4;e.M=M;e.S=S;e.stir.cache_clear()
    q,n,err=e.jet(column,int(U[column]*D),int(L*D),3*D//10000,6*D)
    return q,n,err(0)
def check(q,n,E,column=116):
    assert Q(1,2*P)<Q(3,10000)
    a,b=900,P
    z={}
    wt=weights(a,b,1,M)
    for (i,j,h),v in q.items():
        for k,w in enumerate(wt[j]):
            key=i,k,h+j-k
            z[key]=z.get(key,0)-w*v
    # x in [-1,1], w in [0,1], t=(lambda-L-5400v)/6 in [11/600,1]
    # the pointwise Taylor error only needs y = t+900w/P <= 1.
    assert 0<(76-L)/6<1
    rows=[[0]*(M+1) for j in range(M+1)]
    for (i,k,h),v in z.items():
        rows[k][h]+=v if not i else -abs(v)
    from math import comb
    def row(i):
        s=[sum(comb(M-h,i-h)*u[h] for h in range(i+1)) for u in rows]
        m=Q(0)
        for j in range(M,-1,-1):
            m=s[j]+(m if m<0 else Q(11,600)*m)
        return m/comb(M,i)
    m=min(map(row,range(M+1)))
    lo=(m/b**M-E)/n
    print("Right-hand margin in units 1e-13",lo*10**13//1,"error ceiling in 1e-13",-(-E*10**13//n),flush=True)
    assert lo>0
    print("PASS fixed k=%d, rounded u=%.3f, 70.25+5400v <= lambda <= 76"%(column,U[column]))
if __name__=="__main__":
    density()
    check(*make())
