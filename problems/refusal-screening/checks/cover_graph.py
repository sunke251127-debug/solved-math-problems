"""Check the prescribed-cover counting argument of above.tex, Section 8.

For each edge the witness is obtained from all subsets of vertices.
Calculations of savings are integral or rational throughout. Python >=3.10.
"""
from itertools import combinations
from fractions import Fraction as Q
from collections import Counter


def bitsets(n,k):return [sum(1<<i for i in t) for t in combinations(range(n),k)]


def maximum(t,s):
    if t<=2:return t*(1+(s+3)**2//4)
    return max(t+b+(s+2-b)*(t*b+t*(t-1)//2) for b in range(1,s+2))


def test(t,h):
    n=t+h
    allpairs=[(i,j,(1<<i)+(1<<j)) for i in range(t) for j in range(i+1,n)]
    stats=Counter()
    # A lower bound on a disjoint witness taken directly from all subsets.
    W=[b for k in range(n+1) for b in bitsets(n,k)]
    hit=[sum(1<<k for k,(_,_,a) in enumerate(allpairs) if a&b) for b in W]
    start=(9*t+3)//4+1 if t>=3 else 0
    for F in range(1<<len(allpairs)):
        edges=[(i,j,k) for k,(i,j,_) in enumerate(allpairs) if (F>>k)&1]
        if {j for i,j,k in edges if j>=t}!=set(range(t,n)):continue
        S=[{j for v,j,_ in edges if i==v and j>=t} for i in range(t)]
        missing=[(i,j) for i,j in combinations(range(t),2) if
                 not any((u,v)==(i,j) for u,v,_ in edges)]
        N=[{j if i==u else i for i,j in missing if u in (i,j)} for u in range(t)]
        ext=inner=0
        sizes=[]
        for i,j,k in edges:
            others=F^(1<<k)
            cost=next(b.bit_count() for b,mask in zip(W,hit) if (mask&F)==others)
            sizes.append(cost)
            if j>=t:ext+=max(0,t+len(S[i])-2-cost)
            else:inner+=max(0,t+len(S[i]|S[j])-2-cost)
        E=I=Q(0)
        for i,j in missing:
            for u,v in ((i,j),(j,i)):
                E+=len(S[u]-S[v])*max(0,1-Q(len(S[v]-S[u]),len(N[u])))
            I+=Q(len(N[i]^N[j])-2,2)
        assert ext<=E and inner<=I
        stats['graphs']+=1
        stats['exterior savings']+=ext>0
        stats['internal savings']+=inner>0
        for s in range(start,start+6):
            K=t+s
            if sizes and max(sizes)>=K:continue
            Fscore=n+K*len(sizes)-sum(sizes)
            assert Fscore<=maximum(t,s)
            if t>=3 and Fscore==maximum(t,s):
                assert not missing and all(A==S[0] for A in S)
            stats['parameters']+=1
            stats['equalities']+=Fscore==maximum(t,s)
    print('Prescribed cover, t =',t,'external =',h,dict(stats))


def inequalities():
    checked=0
    for t in range(3,151):
        A=(9*t+3)//4+3
        x=Q(A,2)-Q(t-1,4)+Q(1,2*t)
        z=1+Q(1,t)
        gamma=(1+Q(2,t))**2/4
        a=z-Q(1,2)
        assert 1<x<A-1
        assert -A+2*a*x+Q(t-1,2)*(a**2+1)<0
        bound=-A+x+Q(t-1,2)*(Q(1,4)+z*z+1)+t*gamma+(t-2)*max(0,gamma-Q(1,2))
        assert bound<0
        for R in range(2,2*t-1):
            assert (Q(R-2,2)-max(0,R-t)+gamma*R<=
                    Q(t-2,2)+gamma*t+(t-2)*max(0,gamma-Q(1,2)))
            checked+=1
    print('Scalar missing-pair estimates',checked)
    for s in range(1001):
        A=s+2
        assert (A+2)**2//4+(A-1)**2//4<=2*((A+1)**2//4)
        assert maximum(2,s)==2+A+2*(A*A//4)+(s%2)
    assert maximum(10,30)==3354


def main():
    if not __debug__:raise RuntimeError('Assertions required')
    inequalities()
    for t,end in [(1,7),(2,5),(3,4),(4,2),(5,1)]:
        for h in range(end+1):test(t,h)
    print('Prescribed-cover checks passed')


if __name__=='__main__':main()
