"""Eventual branch and exact limiting slope on the full positive activity axis.
P is the minimum extra length minus two. K denotes one fixed score cutoff.
This selects the eventual answer, not the last weight where a switch occurs.
"""
from fractions import Fraction as Q
from dataclasses import dataclass
from argparse import ArgumentParser
from last_unique import winner,slope
from last_space import flat
@dataclass(frozen=True)
class Branch:
    family:str
    p:int
    k:int
    n:int|None
    rate:Q
def solve(P,K):
    if min(P,K)<1:raise ValueError("P and K must be positive")
    j=K+1-K%2
    if ((P==4 and K>=6) or (P==5 and K>=4) or
        (P==6 and 4<=K<=14) or (P==7 and K in (4,6))):
        p=max(P,5);k=max(K,7) if p==5 else K
        return Branch("III",p,k,2*k+p-3,Q(*flat(p,k)))
    if j<=P:return Branch("D",P,j,None,Q(4,(j+2)*P*P))
    t=j+2
    x,tie=winner(P,t)
    if tie:
        assert (P,t) in ((1,5),(1,7))
        x+=1
    return Branch("IV",P,j,x+j+1+P*((j-1)//2),slope(P,t,x))
def main():
    a=ArgumentParser(description=__doc__)
    a.add_argument('P',type=int);a.add_argument('K',type=int,nargs='+')
    a=a.parse_args()
    for K in a.K:
        b=solve(a.P,K)
        print("P",a.P,"K",K,"eventual",b.family,"p",b.p,"k",b.k,"n",b.n or "infinity",
              "limit(-Gamma/z)",str(b.rate),flush=True)
if __name__=="__main__":main()
