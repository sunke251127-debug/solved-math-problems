"""Shape of the three candidate branches. Integer re-expansion along a sloping strip."""
from medium_jet import P,M,read,make
from edge_jet import plus,diff
from math import comb
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
@lru_cache(None)
def weights(a,b,d,r):
    # replace y by a/b * w + t/d, total degree M
    return [[comb(j,k)*a**(j-k)*b**(M-(j-k))*d**(M-k)
              for k in range(j+1)] for j in range(r+1)]
def diagonal(q,a=2400,b=P,d=20):
    # exact transform, multiplying by b^M d^M
    assert Q(a,b)+Q(1,d)<=1
    t=weights(a,b,d,M)
    z={}
    for (i,j,h),v in q.items():
        for k,w in enumerate(t[j]):
            key=i,k,h+j-k
            z[key]=z.get(key,0)+w*v
    return z,(b*d)**M
def minimum(q):
    # on both x=+/-a, 0<=a<=1, middle variable in [-1,1], w in [0,1].
    # x is converted to degree-M Bernstein form. For each coefficient,
    # discard the signs of the middle variable, then use prefix sums in w.
    low=None
    for s in (-1,1):
        rows=[[0]*(M+1) for j in range(M+1)]
        for j in range(M+1):
            for h in range(M+1-j):
                z=[s**i*q.get((i,j,h),0) for i in range(M+1-j-h)]
                if not any(z):continue
                for r in range(M+1):
                    a=sum(comb(M-i,r-i)*z[i] for i in range(min(r,len(z)-1)+1))
                    rows[r][h]+=a if j==0 else -abs(a)
        for i,u in enumerate(rows):
            m=Q(min(accumulate(u)),comb(M,i))
            low=m if low is None else min(m,low)
    return low
def shape(k,f,n,E):
    # x=(u-U)*10; y=(lambda-70.14)/2.25. w=2623/p.
    # |x|<=1, |y-2400*w/2623|<=1/20
    fx=diff(f,0);fy=diff(f,1);fxx=diff(fx,0)
    h=plus((25,fxx),(-120,fx),(144,f))
    g=plus((18,f),(-5,fy))
    for name,pol,err,unit in [
        ('length',h,25*E[2]+120*E[1]+144*E[0],25),
        ('weight',g,18*E[0]+5*E[1],5)]:
        a,d=diagonal(pol)
        lo=(minimum(a)/d-err)/(unit*n)
        print(k,name,"minimum in units 1e-13",lo*10**13//1,flush=True)
        assert lo>(Q(3,10**8) if name=='length' else 0)
if __name__=='__main__':
    import sys
    for k in map(int,sys.argv[1:]):shape(k,*read(k))
