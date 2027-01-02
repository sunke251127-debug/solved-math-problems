"""Exact single-cutoff intervals for integers P>=381289.
All z>=0 for K<=123. Through 231 P^2 for K>=124.
python -B -S single_value.py 381289 87 88 92 114 115 116 117 123 124 142 --digits 8
The returned first and last endpoints are in the original weight z.
"""
from fractions import Fraction as Q
from functools import lru_cache
from argparse import ArgumentParser
from pathlib import Path
from cutoff_value import Chart,Root,nearest,same_root,Result,solve as high
import json

@lru_cache(None)
def seeds():
    return {k:((u,y),(s,t)) for k,u,y,s,t in
        (map(int,r.split()) for r in Path(__file__).with_name("single_seeds.txt").read_text().splitlines())}
class Band(Chart):
    def __init__(self,p,k):
        super().__init__(p,k)
        self.right=1+15*k*p//64
    def window(self,sign):
        if sign>0:return 561,700
        return (700,1600) if self.k<=115 else (1600,1800)
    def domain(self,l,h,d,sign):
        a,b=self.window(sign)
        return a*d*self.p**2<=8*l<8*h<=b*d*self.p**2
    def acceptable(self,n,l,h,d,sign):
        if not (self.left+1<n<self.right-1 and self.domain(l,h,d,sign)):return False
        a,b=(l,h) if sign>0 else (h,l)
        u,v,w=self.test(n,b,d)
        if not (u[0]>0 and v[0]<=0 and w[0]>0):return False
        u,v,w=self.test(n,a,d)
        # Discrete convexity at a certifies the safe side without
        # comparing a fixed length across a broad activity interval.
        return v[0]>0 and all(x[0]*v[1]>=v[0]*x[1] for x in (u,w))
    def search(self,digits,sign):
        p=self.p
        l,h=self.window(sign)
        l*=p*p;h*=p*p;d=8
        assert (self.minimum(l,d)[1][1][0]>0)==(sign>0)
        assert (self.minimum(h,d)[1][1][0]>0)==(sign<0)
        while True:
            a=l+h;l*=2;h*=2;d*=2
            if (self.minimum(a,d)[1][1][0]>0)==(sign>0):l=a
            else:h=a
            if (h-l)*10**(digits+3)>d:continue
            # At the endpoint every possible attaining length lies close
            # to the limiting minimizer. Check containment independently.
            outside,inside=(l,h) if sign>0 else (h,l)
            n,values=self.minimum(inside,d)
            ns=tuple(n+i-1 for i,pair in enumerate(values) if pair[0]<=0)
            if any(self.test(v,inside,d)[i][0]<=0 for v,i in ((ns[0],0),(ns[-1],2))): continue
            if len(ns)>2:continue
            if len(ns)==1 and self.acceptable(n,l,h,d,sign):return Q(l,d),Q(h,d),ns
            if len(ns)!=2 and (h-l)*10**32>d:continue
            # For the outside endpoint the discrete minimizer need not
            # equal the one just inside. Use the full-band search.
            if self.minimum(outside,d)[1][1][0]<=0:raise ArithmeticError("bad bracket")
            if len(ns)==2 and (h-l)*10**32>d:continue
            if len(ns)==2:
                i,j=ns
                if not same_root(Root(self,i,"O"),Root(self,j,"O"),Q(l,d),Q(h,d)):continue
            return Q(l,d),Q(h,d),ns
    def seed(self, sign):
        if self.k<=115:
            return seeds()[self.k][0 if sign>0 else 1]
        # A rough affine fit is only a starting point for exact Newton steps.
        # The same bisection handles an unsuccessful or missing prediction.
        y = 201*10**9 + ((self.k-116)//2)*7500000000
        u = self.k*(19950000 - (y-200*10**9)*7000//10**9)
        return u, y
    def edge(self,sign,digits,fallback=False):
        p,k=self.p,self.k
        if not fallback:
            u,y=self.seed(sign)
            d=10**(digits+5)
            n=1+nearest(u*p,10**8)
            a=nearest(y*p*p*d,10**9)
            for _ in range(12+2*p.bit_length().bit_length()):
                if not self.left+1<n<self.right-1 or not self.domain(a-1,a+1,d,sign):break
                sol=self.newton(n,a,d,sign)
                if sol is None:break
                nxt,c=sol
                if n==nxt and abs(c-a)<=3:
                    if self.acceptable(n,c-4,c+4,d,sign):
                        return Result(Q(c-4,d),Q(c+4,d),"I",p,k,(n,))
                    break
                n,a=sol
        l,h,ns=self.search(digits,sign)
        return Result(l,h,"I",p,k,ns)

def solve(p,k,digits=8,fallback=False):
    if not __debug__:raise RuntimeError("assertions required")
    if p<381289 or k<1 or digits<0:raise ValueError("requires P>=381289, K>=1, digits>=0")
    if k<=87:return None,None
    if k>=116:
        entry=high(p,k,digits,True,fallback)
        return entry,Band(p,k).edge(-1,digits,fallback) if k<=123 else None
    ch=Band(p,k)
    return ch.edge(1,digits,fallback),ch.edge(-1,digits,fallback)
def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("p",type=int)
    parser.add_argument("k",nargs="+",type=int)
    parser.add_argument("--digits",type=int,default=8)
    parser.add_argument("--json",action="store_true")
    a=parser.parse_args();p=a.p
    for k in a.k:
        u,v=solve(p,k,a.digits)
        def report(t):return t.data(a.digits) if t else None
        ans=dict(P=p,K=k,through=None if k<=123 else 231*p*p,entry=report(u),recovery=report(v))
        if a.json:print(json.dumps(ans),flush=True);continue
        print("P",p,"K",k,"through",ans["through"] or "+infinity",flush=True)
        if not u:print("  safe throughout",flush=True);continue
        for name in ("entry","recovery"):
            t=ans[name]
            if t:print(" ",name,*t["bracket"],"n",*t["n"],flush=True)
            else:print("  still below the reference at the right boundary",flush=True)
if __name__=="__main__":main()
