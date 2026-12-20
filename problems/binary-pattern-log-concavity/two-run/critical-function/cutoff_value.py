"""Exact arithmetic for all cutoffs in the large-pattern theorem.
python -B -S cutoff_value.py 381289 115 139 140 141 384 --digits 8
Use --single for the first failure of one specified cutoff K>=114.
The theorem and the restriction to the certified band are in 03-effective.md.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import comb
from pathlib import Path
from fractions import Fraction as Q
from zeta_value import Result,scaled,same_root,submul,mass,cv
import json

def leader(K):
    if K<=0:raise ValueError("positive cutoff needed")
    return 114 if K<=114 else K+1 if K%2 and K<141 else K

def bands(p,k):
    # Closed integer search band on which the adjacent signs are unimodal.
    if k<384:
        return 1+(3*k*p+15)//16,1+31*k*p//128
    return (p*k+4)//5,11*p*k//50

def stencil(p,k,n):
    """The nine polynomials b_{n+i,k+j}. Pascal differences in n and one shared
    binomial chain for all k+j, grouped by the total inclusion shift q."""
    end=n//p
    assert end*2<k-2 and k>=6
    out=[[[0]*(end+1) for j in range(3)] for i in range(3)]
    for q in range(end+1):
        x=n-2-p*q
        d=2*k-2*q-4
        if x<d:continue
        b=[comb(x,d)]
        f=comb(k-1-q,q)
        for g in range(q,-1,-1):
            if not b[0]:break
            for j in range(len(b),8):
                b.append(b[-1]*(x-d-j+1)//(d+j))
            c=f if (q-g)%2==0 else -f
            for j in range(3):
                i=k+j
                h=c*(i-g)//(i-g-q)
                l=2+2*j
                a0=c*b[l]+h*b[l+1]
                a1=c*b[l-1]+h*b[l]
                a2=c*b[l-2]+h*b[l-1]
                out[0][j][g]+=a0
                out[1][j][g]+=a0+a1
                out[2][j][g]+=a0+2*a1+a2
                c=h
            if g:
                f=f*(k-g)*g//((k-g-q)*(q-g+1))
                d+=2;b=b[2:]
    assert all(row[0]>0 and min(row)>=0 for vec in out for row in vec)
    return out
def jet(r,a,d):
    """Return the scaled polynomial value and Euler derivative."""
    g=h=0;q=1
    for i in range(len(r)-1,-1,-1):
        u=r[i]*q
        g=g*a+u;h=h*a+i*u;q*=d
    return g,h
def nearest(a,b):
    if b<0:return nearest(-a,-b)
    return (2*a+b)//(2*b)

class Chart:
    def __init__(self,p,k):
        self.p,self.k=p,k
        self.j=k+1-k%2
        self.A=mass(p,self.j)
        self.left,self.right=bands(p,k)
        self.stencil=lru_cache(maxsize=3)(lambda n:stencil(p,k,n))
    def ref(self,a,d):
        k,j=self.k,self.j
        c,h=jet(self.A,a,d)
        w=a**j; u=d*c*c
        r=(j+1)*(u-(j+1)*w);s=(j+2)*u
        if r*(k+2)>s*(k+1):
            return k+1,k+2,0,1,"Q"
        return r,s,-(j+1)**2*w*(j*c-2*h),s*c,"O"
    def test(self,n,a,d):
        # Return numerator-denominator pairs for G-D at n-1,n,n+1
        ref,den,_,_,_=self.ref(a,d)
        k=self.k+1
        def eval(row):
            x,y,t=[scaled(v,a,d) for v in row]
            return (k*den-ref)*y*y-k*den*x*t,den*y*y
        return tuple(map(eval,self.stencil(n)))
    def newton(self,n,a,d,sign=1):
        # Only predicts a trial length and ordinate. Never used for acceptance.
        ref,den,rd,re,_=self.ref(a,d)
        k=self.k+1
        left,mid,right=self.stencil(n)
        (x,h),(y,i),(t,j)=[jet(v,a,d) for v in mid]
        gap=(k*den-ref)*y*y-k*den*x*t
        deriv=k*(2*x*t*i-y*(h*t+x*j))*re-rd*y**3
        if sign*deriv>=0:return None
        da=nearest(-a*gap*y*re,den*deriv)
        def diff(row):
            u,v,w=[scaled(c,a,d) for c in row]
            return x*t*v*v-u*w*y*y,v*v
        l,b=diff(left);r,c=diff(right)
        if l*c+r*b<=0:return None
        dn=nearest(l*c-r*b,2*(l*c+r*b))
        return n+dn,a+da
    def bracket(self,n,l,h,d):
        if not self.left+1<n<self.right-1:return False
        if not 561*d*self.p**2<=8*l<8*h<=584*d*self.p**2 or h-l>d:return False
        a,b,c=self.test(n,h,d)
        if not(a[0]>0 and b[0]<=0 and c[0]>0):return False
        return self.test(n,l,d)[1][0]>0
    def minimum(self,a,d):
        # Find a discrete minimizer at a fixed activity, by the signs of
        # the adjacent differences. Reached only if prediction is inconclusive.
        l,h=self.left,self.right
        while l<h:
            m=(l+h)//2
            _,(u,v),(w,z)=self.test(m,a,d)
            if u*z<=w*v:h=m
            else:l=m+1
        return l,self.test(l,a,d)
class Root:
    def __init__(self,chart,n,branch):
        self.n=n;self.chart=chart;self.branch=branch
    def poly(self):
        chart=self.chart
        k=chart.k;j=chart.j
        a,b,c=chart.stencil(self.n)[1]
        mul=cv.pmul
        if self.branch=="Q":
            return submul(mul([k+1],b,b),mul([k+2],a,c))
        C=mul(chart.A,chart.A)
        e=(k+1)*(j+2)
        return submul(mul([(e-j-1)*x for x in C]+[(j+1)**2],b,b),
                      mul([e],C,a,c))
def search(chart,digits):
    p,k=chart.p,chart.k
    d=8;lo=561*p*p;hi=584*p*p
    assert chart.minimum(lo,d)[1][1][0]>0 and chart.minimum(hi,d)[1][1][0]<0
    tried=False
    while True:
        lo*=2;hi*=2;d*=2
        a=(lo+hi)//2
        n,probes=chart.minimum(a,d)
        if probes[1][0]>0:lo=a
        else:hi=a
        if (hi-lo)*10**(digits+2)>d:continue
        n,probes=chart.minimum(hi,d)
        if chart.bracket(n,lo,hi,d):return Q(lo,d),Q(hi,d),(n,)
        if tried or (hi-lo)*10**32>d:continue
        other=[n+i-1 for i,x in enumerate(probes) if i!=1 and x[0]<=0]
        if len(other)!=1:continue
        m=other[0]
        if chart.test(m,hi,d)[0 if m<n else 2][0]<=0:continue
        b=chart.ref(lo,d)[-1]
        if b!=chart.ref(hi,d)[-1]:continue
        l,h=Q(lo,d),Q(hi,d)
        if same_root(Root(chart,n,b),Root(chart,m,b),l,h):
            return l,h,tuple(sorted((n,m)))
        tried=True

@lru_cache(None)
def seeds():
    return {k:(u,y) for k,u,y,*_ in (map(int,s.split()) for s in
        Path(__file__).with_name("frontier_seeds.txt").read_text().splitlines())}
def predict(p,k,d):
    if k<=384:
        t,y=seeds()[k]
        return nearest(t*p,10**8)+nearest(15*k,100)+1,nearest(y*p*p*d,10**9)+5500*p*d
    x=Q("0.21131420851554285938")*k+Q("0.21368")-Q("0.7")/k
    y=Q("72.86858424092458557")-Q("335.55758")/k-Q("169.4407")/(k*k)
    return round(p*x)+round(Q(13,100)*k),round((p*p*y+p*(5673-Q(38600,k)))*d)
def solve(p,K,digits=8,single=False,fallback=False):
    if not __debug__:raise RuntimeError("assertions required")
    if p<381289 or digits<0 or K<1 or (single and K<114):
        raise ValueError("requires P>=381289, K>=1, digits>=0 and K>=114 for --single")
    k=K if single else leader(K)
    chart=Chart(p,k)
    if not fallback:
        d=10**(digits+4)
        n,a=predict(p,k,d)
        for _ in range(12+2*p.bit_length().bit_length()):
            if not chart.left+1<n<chart.right-1 or not 561*d*p*p<=8*a<=584*d*p*p:break
            update=chart.newton(n,a,d)
            if update is None:break
            m,c=update
            if n==m and abs(c-a)<=3:
                if chart.bracket(n,c-4,c+4,d):
                    return Result(Q(c-4,d),Q(c+4,d),"I",p,k,(n,))
                break
            n,a=m,c
    a,b,ns=search(chart,digits)
    return Result(a,b,"I",p,k,ns)
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("p",type=int)
    parser.add_argument("k",type=int,nargs="+")
    parser.add_argument("--digits",type=int,default=8)
    parser.add_argument("--single",action="store_true")
    parser.add_argument("--json",action="store_true")
    a=parser.parse_args()
    for K in a.k:
        r=solve(a.p,K,a.digits,a.single)
        v=r.data(a.digits);v.update(P=a.p,K=K,single=a.single)
        if a.json:print(json.dumps(v),flush=True)
        else:print("P",a.p,"K",K,"k",r.k,"z",*v["bracket"],"n",*r.lengths,flush=True)
if __name__=="__main__":main()
