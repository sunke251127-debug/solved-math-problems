"""Exact cross-check of the smoothing identity, moments and error estimate."""
from math import comb,factorial
from fractions import Fraction as Q
from functools import lru_cache
@lru_cache(None)
def f(h,l,x):
    n=h+l
    return sum(((-1)**a*comb(h,a)*(x-a)**n for a in range(h+1) if x>=a),Q(0))/factorial(n)
@lru_cache(None)
def B(p,h,l,N):
    n=h+l
    return Q(sum((-1)**a*comb(h,a)*comb(N-p*a,n)
                 for a in range(h+1) if N>=p*a),p**n)
def weights(n):
    x=Q(n+1,2)
    w={j:sum(((-1)**a*comb(n+1,a)*(x+j-a)**n for a in range(n+2) if x+j>=a),Q(0))/factorial(n)
       for j in range(-n,n+1)}
    assert all(q>=0 and q==w[-j] for j,q in w.items())
    assert sum(w.values())==1 and sum(j*j*q for j,q in w.items())==Q(n+1,12)
    return {j:q for j,q in w.items() if q}
def check():
    W={d:weights(d) for d in range(2,122)}
    total=0
    for p in [2,3,5,7,11,15]:
        for h in range(9):
            for l in range(4,10):
                d=h+l
                for N in range(0,p*(h+3)+2):
                    u=Q(N,p)
                    x=f(h,l,u-Q(d-1,2*p))
                    assert x==sum(q*B(p,h,l,N-j) for j,q in W[d].items())
                    assert 0<=x-B(p,h,l,N)<=Q(d+1,24*p*p)*f(h,l-2,u)
                    total+=1
    print("PASS smoothing and error",total,"spline inputs, degrees 2..121 for moments")
if __name__=="__main__":check()
