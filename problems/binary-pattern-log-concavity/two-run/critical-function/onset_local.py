"""Independent bivariate expansion at every long first contact.
Taylor variables x=1/n, u=z-z*. Fractional powers are never used.
"""
from math import comb,isqrt
from collections import defaultdict
from functools import lru_cache
from critical import critical
from second import Box, D, box

def times(A,B):
    C=defaultdict(lambda:box(0))
    for (i,j),x in A.items():
        for (p,q),y in B.items():
            if i+j+p+q<=3 and j+q<=2:
                C[i+p,j+q]+=x*y
    return C

def quotient(A,B):
    C={}
    b=B[0,0]
    assert b.lo>0
    for l in range(4):
        for j in range(min(2,l)+1):
            i=l-j
            a=A[i,j]
            for (p,q),t in C.items():
                if i>=p and j>=q:a-=t*B[i-p,j-q]
            C[i,j]=a/b
    return C

@lru_cache(None)
def elementary(s):
    # Coefficients of product_{a=0}^{s-1}(1-(l+a)x) through x^3.
    T={(0,0):1}
    for a in range(s):
        X=defaultdict(int)
        for (t,b),c in T.items():
            X[t,b]+=c
            if t<3:
                X[t+1,b]-=c*a
                X[t+1,b+1]-=c
        T=X
    return T

def jet(p):
    k,(l,h)=critical(p,67)
    z=Box(l.numerator*D//l.denominator,-(-h.numerator*D//h.denominator))
    L=isqrt(z.hi//D)+p+2
    # M[i,t,d] is [u^d] of sum_l l^t [x^l]H_i(x,z+u)/L^i.
    M=defaultdict(lambda:box(0))
    M[0,0,0]=box(1)
    S=[sum(a**t for a in range(1,p+1)) for t in range(4)]
    for i in range(1,k+2):
        for t in range(4):
            for d in range(3):
                for a in range(t+1):
                    M[i,t,d]+=comb(t,a)*(M[i-1,a,d]*S[t-a]/L+
                            (M[i-2,a,d]*z+M[i-2,a,d-1])*p**(t-a)/(L*L))
    def row(i):
        A=defaultdict(lambda:box(0))
        for (t,b),c in elementary(i+1).items():
            for d in range(min(3-t,2)+1):
                A[t,d]+=c*M[i,b,d]
        return A
    X=row(k)
    R=quotient(times(row(k-1),row(k+1)),times(X,X))
    H={t:-v*(k+1)**2/(k+2) for t,v in R.items()}
    # The constant term G(n=infinity) is O_k. At k-1 the same branch is selected.
    O=k+1+H[0,0]
    assert (O*(k+1)-k).hi<0
    assert H[1,0].lo<=0<=H[1,0].hi
    A=-H[1,1];B=H[2,0]
    assert A.lo>0 and B.lo>0
    c=2*B/A
    d=(c*c*H[1,2]+2*c*H[2,1]+3*H[3,0])/(2*B)
    db=(c*c*H[1,2]+2*c*H[2,1]+4*H[3,0])/(4*B)
    return k,[z,O,A,B,c,d,db,B/(c*c),B/(c**4)]

def digits(a,m=12):
    t=a.lo*10**m//D
    assert (t+1)*D>=a.hi*10**m,(a,m)
    u,v=divmod(abs(t),10**m)
    return ("-" if t<0 else "")+str(u)+"."+str(v).zfill(m)

if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    print("All displayed reals are lower endpoints of intervals of width 1e-12 (last two: 1e-45).")
    print("P k z O A B c d d_boundary A^2/(4B) B/c^4")
    for p in [1,2,3,4,*range(8,35)]:
        k,r=jet(p)
        print(p,k,*(digits(t,45 if i>=7 else 12) for i,t in enumerate(r)),flush=True)
    print("PASS 31 critical columns, 62 individual cutoffs")
