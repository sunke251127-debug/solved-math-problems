"""Exact bivariate derivative signs on the omitted k=114 rectangle.
No numerical roots are needed here. All terms use one common denominator.
"""
from math import factorial,comb
from edge_contacts import CENTERS
from fractions import Fraction as Q

S=2**22
U=24*S+37*S//128
Y=70*S+139*S//1024
dU=S//128
dY=294172345-Y
K=114
I=K+1
dmax=16
def products(a,b,D):
    c={}
    for (i,j),x in a.items():
        for (h,k),y in b.items():
            if i+j+h+k<=D:
                key=i+h,j+k
                c[key]=c.get(key,0)+x*y
    return c

def add(a,b):
    return {t:a.get(t,0)+b.get(t,0) for t in a.keys()|b.keys()}

def scale(a,t):
    return {k:v*t for k,v in a.items()}

def build(x,z,D):
    # Values at (x/S + X*dU/S, z/S + Y'*dY/S), with total order D.
    M=2*K+4
    def row(i):
        f={}
        for j in range(25):
            n=2*i-1-2*j
            q=comb(i-j,j)*(factorial(M)//factorial(n))*S**(M-j-n)
            xp=[comb(n,h)*dU**h*sum((-1)**a*comb(i-2*j,a)*(x-S*(a+j))**(n-h)
                              for a in range(25-j)) for h in range(D+1)]
            assert min(xp)>0
            for b in range(min(j,D)+1):
                t=q*comb(j,b)*dY**b*z**(j-b)
                for h in range(D-b+1):f[h,b]=f.get((h,b),0)+xp[h]*t
        return f
    m={(0,t):sum(comb(I-j,j)*S**(I-j)*comb(j,t)*dY**t*z**(j-t)
               for j in range(t,I//2+1)) for t in range(D+1)}
    Z={(0,t):S**I*comb(I,t)*dY**t*z**(I-t) for t in range(D+1)}
    m2=products(m,m,D)
    assert (K+2)**3*Z[0,0]>m2[0,0]
    c=(K+1)*(K+3)
    t=add(scale(m2,c-K-2),scale(Z,(K+2)**2))
    p,q,r=map(row,[K,K+1,K+2])
    return (products(t,products(q,q,D),D),
            products(scale(m2,c),products(p,r,D),D))

def main():
    u,z=map(Q,CENTERS[K])
    assert Q(U,S)<u-Q(2,10**38)<u+Q(2,10**38)<Q(U+dU,S)
    assert Q(Y,S)<z-Q(2,10**49)<z+Q(2,10**49)<Q(Y+dY,S)
    def bound(k,t):
        j=k+1-k%2
        m=sum(comb(j-i,i)*t**i for i in range(j//2+1))
        return min(Q(k+1,k+2),Q(j+1,j+2)*(1-(j+1)*t**j/m**2))
    assert bound(113,Q(Y,S))<Q(991,1000)<bound(114,Q(Y+dY,S))
    print("PASS strict gap to all cutoffs below 114")
    a,b=build(U,Y,dmax)
    A,B=build(U+dU,Y+dY,2)
    for i,j,sign in [(2,0,1),(0,1,-1)]:
        positive,negative,nmax=(a,b,B) if sign==1 else (b,a,A)
        l=i,j
        co=lambda v: { (k-i,m-j):val*comb(k,i)*comb(m,j) for (k,m),val in v.items() if k>=i and m>=j}
        p,q=co(positive),co(negative)
        # Each side has nonnegative derivatives up to dmax+1. Its Taylor
        # remainder lies between zero and its remainder at the top corner.
        remainder=nmax[l]-sum(q.values())
        assert remainder>=0
        const=p[0,0]-q[0,0]
        loss=sum(max(0,q[t]-p[t]) for t in q if t!=(0,0))
        assert const>loss+remainder
        print(i,j,sign,"loss ppm",(loss*10**6)//const,"tail ppb",(remainder*10**9)//const)
    print("PASS local convexity and weight slope")
if __name__=="__main__":main()
