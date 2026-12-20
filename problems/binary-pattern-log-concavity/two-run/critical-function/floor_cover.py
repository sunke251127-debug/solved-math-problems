"""Certify avoidance of small integer neighborhoods by summed floors.
No enumeration to the upper cutoff. Only integer arithmetic in the recursion.
"""
from fractions import Fraction as Q
from math import gcd

def summed(n,a,b,m):
    # sum floor((a*i+b)/m), i=0,...,n-1, m>0
    t=0
    while n:
        u,a=divmod(a,m)
        v,b=divmod(b,m)
        t+=u*n*(n-1)//2+v*n
        n,b=divmod(a*n+b,m)
        a,m=m,a
    return t

def close_points(l,h,coef,margin,digits=55):
    # T(p)=x*p+b+c/p; certify distance > margin/p^2 except the returned points
    d=10**digits
    (x,X),(b,B),(c,C)=[(u*d//1,-(-v*d//1)) for u,v in coef]
    assert l>0 and C<0 and h>=l and margin>=0
    out=[];count=0
    def rec(s,t):
        nonlocal count
        count+=1
        # Lower endpoint increasing. Upper bound has no interior maximum.
        left=b+x*s+(c*s-margin*d)//(s*s)-1
        right=B+X*s+1+max((C*r+margin*d)//(r*r) for r in (s,t))
        n=t-s+1
        q=summed(n,X,right,d)-summed(n,x,left,d)
        assert q>=0
        if q==0:return
        if t==s:out.append(t);return
        m=(t+s)//2
        rec(s,m);rec(m+1,t)
    # Double the length of the parameter band to bound recursion depth.
    s=l
    while s<=h:
        t=min(h,2*s-1)
        rec(s,t)
        s=t+1
    return out,count

def test():
    for m in range(1,12):
        for n in range(0,13):
            for a in range(-7,14):
                for b in range(-8,17):
                    assert summed(n,a,b,m)==sum((a*j+b)//m for j in range(n))
    print("PASS signed Euclidean floor sums")

if __name__=='__main__':test()
