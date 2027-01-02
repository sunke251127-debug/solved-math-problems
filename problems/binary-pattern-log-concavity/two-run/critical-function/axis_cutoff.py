"""Explicit right-ray bounds for the all-activity search.
The values only restrict p,k. They are not last-switch weights or a full CAD.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from argparse import ArgumentParser
from math import isqrt

C_POWER=32786
C=1<<C_POWER
@dataclass(frozen=True)
class Ray:
    P:int
    K:int
    j:int
    start:int
    factor:int
    @property
    def product_limit(self):return self.factor*C
    def max_p(self):return isqrt(self.product_limit//self.K)
    def max_k(self,p):
        if p<self.P:return 0
        if p==1:return self.j
        return self.product_limit//(p*p)
    def allows(self,p,k):
        return p>=self.P and self.K<=k<=self.max_k(p)

def ray(P,K):
    if min(P,K)<1:raise ValueError("P,K are positive integers")
    j=K+1-K%2
    if P==1:return Ray(P,K,j,(j+4)**3,3)
    return Ray(P,K,j,8*P*P*(j+1)**2,P*P*(j+2))

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("P",type=int)
    parser.add_argument("K",nargs="+",type=int)
    args=parser.parse_args()
    for K in args.K:
        r=ray(args.P,K)
        print("P",r.P,"K",r.K,"j",r.j,"z >=",r.start)
        if r.P==1:print(" p=1: k <=",r.j)
        print(f" p>={max(r.P,2)}: p^2 k <= {r.factor} * 2^{C_POWER}")
if __name__=="__main__":main()
