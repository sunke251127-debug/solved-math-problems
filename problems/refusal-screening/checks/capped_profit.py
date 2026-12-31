"""Local inequalities for the graph proof with capped weights.

All endpoints, adverse degrees and comparisons use integers / fractions.
This is finite arithmetic. The graph reduction and the range not visited
here require the accompanying proofs. Python 3.10+, no packages.
"""
from fractions import Fraction as Q
from math import isqrt
from collections import Counter


def scale(h):
    return h*(h-1)*(h-2)


def tie(h,d,R):
    # Minimum at r=0 or R. r is the number of outside neighbours.
    return min(Q(2,(d+1)*scale(h)),
               Q(2*(R+1),(R+1+d)*scale(h+R)))


def heavy_tie(h,R):
    # Opposing endpoint a nonleaf, d=1. For r=0 its degree is >=2.
    v=Q(4,3*scale(h))
    if R==0:return v
    return min(v,Q(4,3*scale(h+1)),Q(2*(R+1),(R+2)*scale(h+R)))


def best_leaf(h,D,lo,p):
    # f(L+1)-f(L)=1/[h(h-L)(h-L-1)]-p.
    b=p.denominator//(h*p.numerator)
    y=(1+isqrt(1+4*b))//2
    L=max(lo,min(D,h-y))
    assert L==lo or (h-L+1)*(h-L)>b
    assert L==D or (h-L)*(h-L-1)<=b
    return L,Q(L-1,h*(h-1)*(h-L))+(D-L)*p


def verify(t,c,stats,fail):
    n=t+c+1
    A=(t+1)+c*t*(t+1)//2
    for m in range(1,c+1):
        h=n-m
        R=n-2
        zterm=Q(4*A,scale(h+R))
        extra=Q(2*A,h*(h-1))-m
        assert extra>=Q(2,h-1) and (m==c or extra>Q(2,h-1))
        stats['weights']+=1
        for d in range(1,min(h,16)):
            if extra*d>2:
                stats['base stops']+=1
                break
            if (A*d*(h-1)*tie(h,d,R)>1 and zterm*d*(h-1)>2):
                stats['defect stops']+=1
                break
            # Necessary after deleting the two endpoints.
            D0=max(d,1-d+(c*t+c)//(c+1))
            stats['degrees before pruning']+=max(0,h-D0)
            for D in range(D0,h):
                need=Q(1,d)+Q(1,D)-extra
                if need<0:
                    stats['base savings']+=h-D
                    break
                if d==D==t and m==c:
                    stats['complete']+=1
                    continue
                if d==1:
                    lo=max(1,c*(t-D))
                    if lo>D:continue
                    p=heavy_tie(h,n-2-D)
                    L,amount=best_leaf(h,D,lo,p)
                    gain=A*amount+(h-1-D)*zterm
                    stats['leaf']+=1
                    if gain<=need:fail.append((t,c,m,d,D,'L',L,lo,gain-need))
                else:
                    X=A*tie(h,D,n-2-d)
                    Y=A*tie(h,d,n-2-D)
                    a=max(0,d+D-h)
                    b=d-1
                    assert a<=b
                    # The expression is affine in the common degree.
                    r=a if zterm>=X+Y else b
                    gain=(d-1-r)*X+(D-1-r)*Y+(h-d-D+r)*zterm
                    stats['both nonleaves']+=1
                    if gain<=need:fail.append((t,c,m,d,D,'r',r,a,b,gain-need))


def details(t,c,m,d,D):
    """Refine the local cost using leaves and the number of weight-one
    edges forced/allowed by the induction inequality."""
    n=t+c+1
    h=n-m
    A=(t+1)+c*t*(t+1)//2
    zterm=Q(4*A,scale(h+n-2))
    need=Q(1,d)+Q(1,D)+m-Q(2*A,h*(h-1))
    assert c==2 and m==2
    def side(d,D,count,leaves):
        # x is adjacent only to D; d is the competing degree.
        v=Q(2,(1+d)*scale(h))
        def price(weight):
            R=n-1-D-weight
            assert R>=0
            a=Q(4,(d+2)*scale(h))
            if R>0:
                a=min(a,Q(4,(d+2)*scale(h+1)),Q(2*(R+1),(d+R+1)*scale(h+R)))
            return a
        base=price(2)
        return (leaves*v+(count-leaves)*base,[base-price(1)]*(count-leaves))
    cases=[]
    for r in range(max(0,d+D-h),d):
        for i in range(d-r):
            for j in range(D-r):
                budget=1+r+i+j+c*(d+D-1-t)
                if budget<0:continue
                # If a vertex disappeared and the residual graph attained
                # equality, the original witness would exceed t-1.
                if r+i+j>0:budget-=1
                if budget<0:continue
                x,px=side(D,d,d-1-r,i)
                y,py=side(d,D,D-1-r,j)
                multi=Q(j*(j-1),scale(h)*(h-j-1)) if d==1 else 0
                gain=A*(x+y+multi-sum(sorted(px+py,reverse=True)[:budget]))+(h-d-D+r)*zterm
                if gain<=need:cases.append((t,d,D,r,i,j,budget,gain-need))
    return cases


def main(stop=240):
    if not __debug__:raise RuntimeError('Enable assertions')
    stats=Counter()
    fail=[]
    for c in range(2,20):
        for t in range(2*c+2,stop):
            verify(t,c,stats,fail)
    print('Capped graph integer range, t <',stop,dict(stats),flush=True)
    print('Cases needing additional restrictions',len(fail),flush=True)
    assert all(6<=v[0]<=15 and v[1]==2 and v[2]==2 for v in fail)
    bad=[row for v in fail for row in details(*v[:5])]
    print('After incident-edge restrictions',bad,flush=True)
    assert len(bad)==1 and bad[0][:7]==(6,3,3,2,0,0,0)
    # The two common neighbours cannot both survive the deletion.
    # If even one is isolated, all residual witnesses hit a triangle.
    t=6
    assert 4+5*2+(t-1)**2 < (t+1)**2
    print('Capped graph arithmetic passed')


if __name__=='__main__':main()
