"""Exact finite verification in the rank-two proof. No external dependencies.
eps=1 tests the next integer. eps=0 allows equality in the extremal case.
All comparisons are integer or Fraction. Calling run() needs no input data.
"""
from fractions import Fraction as Q
from math import comb
from functools import cache
from pathlib import Path
import csv
OUT=Path(__file__).resolve().parent/'结果'

def H(n):
    if n==3:return 4 # exceptional ISP(1,2), two disjoint pairs
    h=(2*n+2)//3
    return h+(n-h)*comb(h,2)

@cache
def K(z):
    return 1/(Q(z)*(z-1)*(z-2))

def coarse(n,h,eps=1):
    """For a fixed local size h, cover all degrees by convexity."""
    q=H(n)+eps
    a=Q(q,comb(h,2))-(n-h)-Q(2,h-1)
    z=1-Q(1,h-1)-q*(h-2)*K(h+n-1)
    return a>2*max(0,z) if eps else a>=0 and a>2*z

def options(n,h,d,D,R,eps=1):
    """d<=D are edge-end degrees. Iterate all locally possible costs.
    Returns lower bounds on the probability mass charged to one edge.
    R is an upper bound on the maximum degree.
    """
    assert 1<=d<=D<h<=n and D<=R<=n-1
    t=n-h
    a,b=d-1,D-1
    capA=a*min(n-1-d,t+b)
    capB=b*min(n-1-D,t+a)
    delta=H(n)-H(n-1)+eps-1
    base=Q(1,comb(h,2))
    for c in range(max(0,d+D-h),d):
        X,Y,Z=a-c,b-c,h-d-D+c
        if 2+X+Y+c+t+capA+capB<=delta:continue
        z=base+4*Z*K(h+R)
        for i in range(X+1):
            for j in range(Y+1):
                need=delta-1-c-i-j-t
                if need>capA+capB:continue
                cost=z+(i+j)*K(h)
                # Neighbours other than the i+j leaves.
                for count,degree,capOther in ((X-i,d,capB),(Y-j,D,capA)):
                    if count:
                        su=(degree-1)*(n-1-degree)-max(0,need-capOther)
                        assert su>=0
                        cap=min(R-1,n-1-degree,Q(su,count))
                        cost+=count*K(h+cap)
                yield cost

def single(n,h,d,D,eps=1):
    """Prove every such edge has g<(H+eps)L, or request a full check."""
    a,b=d-1,D-1
    t=n-h
    g=t+Q(1,d)+Q(1,D)
    need=g/(H(n)+eps)
    base=Q(1,comb(h,2))
    if base+(2*h-2-d-D)*K(h+n-1)>need:return True
    if 2+(h-2)+t+a*min(n-1-d,t+b)+b*min(n-1-D,t+a)<=H(n)-H(n-1)+eps-1:return True
    # Coarsen by ignoring the leaf count. Affine in the common neighbour count.
    def rough(c):
        return base+(a-c)*K(h+n-1-d)+(b-c)*K(h+n-1-D)+4*(h-d-D+c)*K(h+n-1)
    if min(rough(max(0,d+D-h)),rough(d-1))>need:return True
    return all(z>need for z in options(n,h,d,D,n-1,eps))

def no_edge_exception(n,eps=1):
    for h in range(3,n+1):
        if coarse(n,h,eps):continue
        for d in range(1,h):
            for D in range(d,h):
                if not eps and d==D==h-1:continue
                if not single(n,h,d,D,eps):return False
    return True

def check_by_degree(n,R,eps=1):
    """Rounded aggregate bound. All edges with right endpoint degree R
    pay the smallest slack in their class. There are at least R of them."""
    rows=[]
    for h in range(3,n+1):
        for d in range(1,min(h,R+1)):
            for D in range(d,min(h,R+1)):
                g=n-h+Q(1,d)+Q(1,D)
                cost=min(options(n,h,d,D,R,eps),default=None)
                if cost is not None:rows.append((g,cost,D))
    if not any(D==R for _,_,D in rows):return None
    M=max(g/L for g,L,_ in rows)
    loss=min(M*L-g for g,L,D in rows if D==R)
    assert loss>=0
    return M,loss,M-R*loss

def run():
    if not __debug__:raise RuntimeError("Do not run with -O")
    OUT.mkdir(exist_ok=True)
    results=[];tight=[]
    for n in range(4,400):
        assert H(n)==max(h+(n-h)*comb(h,2) for h in range(2,n+1))
        if all(coarse(n,h) for h in range(3,n+1)):
            proof='convex'
        elif no_edge_exception(n):
            proof='edge'
        else:
            proof='maximum degree'
            for R in range(1,n):
                answer=check_by_degree(n,R)
                if answer is None:
                    tight.append((n,R,'','','','impossible'))
                    continue
                M,loss,bound=answer
                if bound>=H(n)+1:
                    raise AssertionError((n,R,M,loss,bound,H(n)))
                tight.append((n,R,M,loss,bound,H(n)+1-bound))
        results.append((n,H(n),proof))
    for name,fields,rows in [
        ('isp2.csv',['a','maximum','certificate'],results),
        ('isp2_degree.csv',['a','max_degree','M','minimum_loss','upper','margin_to_next_integer'],tight)]:
        with (OUT/name).open('w',encoding='utf8',newline='') as fp:
            w=csv.writer(fp);w.writerow(fields);w.writerows(rows)
    print('exact rank-2 certificate through 399, rows',len(results),len(tight))
    for t in ['maximum degree','edge','convex']:
        seq=[n for n,v,proof in results if proof==t]
        if seq:print(t,len(seq),min(seq),max(seq))
    print('smallest positive margin',min((r[-1],r[:2]) for r in tight if r[-1]!='impossible'))

if __name__=='__main__':run()
