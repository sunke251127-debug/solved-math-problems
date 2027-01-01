"""Section 7, second-transition bounds. Python 3.10+ with assertions enabled.

The inequalities for unbounded parameters are proved in layers.pdf. This file
audits instances, signs and rounding by independent integer or rational tests.
It also builds and checks full three-layer networks for the mixed construction.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations, product
import sys
from contacts import audit
from contacts_check import sample
from layers import Layers
from large_excess import split, best


def mixed(t,s,p,check=False):
    """Use nested segments on the left and private sets on the right."""
    q=t-p
    assert p>=1 and q>=2 and s>=t
    C=s+3
    B=(s+4-t)//2
    c=(C-p)//2
    b=B+p-1
    total=t+(C-1)*p*q+q*c*(C-p-c)+b
    for i in range(p):
        total+=(B+i)*(s+2-q-B-i)+i*(i+1)//2
    eps=C-q-B-b
    eta=C-p-2*c
    assert eps in (0,1) and eta in (0,1)
    assert s+2-b-c>=1 and b+q<=s+1
    assert 12*(total-t)==(3*(t*C*C+(t-4)*p*q)+p*(p*p-1)
                           -3*(p*eps+q*eta)-6*(p-1)*(B+b-1))
    if not check:
        return total
    m={}
    for i,j in product(range(p),range(q)):
        m[i,j]=s+2-(B+i)-c
    for i in range(p):
        for x in range(B+i):
            first=next(h for h in range(p) if B+h>x)
            m[i,q+x]=s+2-(B+i)+first
    for j in range(q):
        for x in range(c):
            m[p+j*c+x,j]=s+2-c
    assert min(m.values())>=1
    data=sample(p+q*c,q+b,m)
    data["middle"]=[]  # retain just the actual middle vertices on the routes
    graph=Layers(data)
    a,cut,first,W,path,stats=audit(graph)
    assert a==len(cut)==t and graph.n==total
    assert all(x<=t+s for x in first)
    assert all(set(e)&set(cut) for e in graph.routes)
    routes=set(graph.routes)
    checked=set()
    for v in range(graph.n):
        assert path[v] in routes and set(path[v]).intersection(W[v])=={v}
        if W[v] not in checked:
            cover=set(W[v])
            assert len(cover)==first[v] and all(cover.intersection(e) for e in routes)
            checked.add(W[v])
    print("mixed",t,s,p,"order",graph.n,"pivotal budgets",sorted(Counter(first).items()),stats)
    return total


def rounding():
    # Enclose the root and both constants by rational arithmetic.
    cubic=lambda x: 8*x**3-12*x**2+3
    lo,hi=R(2,3),R(17,25)
    for _ in range(77):
        mid=(lo+hi)/2
        if cubic(mid)>0:lo=mid
        else:hi=mid
    assert cubic(lo)>0>cubic(hi)
    kl=(1-4*(1-lo)**3)/(24*hi)
    ku=(1-4*(1-hi)**3)/(24*lo)
    ll=(lo**2-hi+R(1,2)+kl)/hi
    lu=(hi**2-lo+R(1,2)+ku)/lo
    assert R(53252,10**6)<kl<ku<R(53253,10**6)
    assert R(494926,10**6)<ll<lu<R(494927,10**6)
    tests=0
    for t in range(10,1501):
        p=int(lo*t+R(1,2))
        assert p==int(hi*t+R(1,2))
        top=int(kl*t*t+ll*t-4)
        assert top==int(ku*t*t+lu*t-4)
        for s in sorted({t, t+1, top-1, top}):
            if not t<=s<=top:continue
            u=mixed(t,s,p)
            v=split(t,s,best(t,s))
            assert 240*(u-v)>=37*t-240>0
            tests+=1
    print("rounded mixed comparisons",tests)


def algebra():
    # Use exact fractions at and around the two thresholds.
    total=0
    for t in range(6,301):
        C=max(16*t,(5*t*t+23)//24+8*t)
        f=split(t,C-3,best(t,C-3))
        assert C*C-(2*t+6)*C-10*t+25>=0
        assert (C-3*t)**2>=8*t*C+32*t*t
        assert (C-3*t)**2>=4*(t**3+t*t+t)
        assert 16*(f-t)>=4*t*C*C+(t-4)*t*t-4*t
        for g in range(t+1):
            ell=t-g
            assert (t-g)**2*(3*t-g)==3*t*(2*g-t)**2-g*(g*g+7*g*t-5*t*t)
            if g>=2:
                u=g*g*8+7*g*ell+96*ell+100*g-24*C
                v=g*g+7*g*t-5*t*t-24*t
                assert u<=v
                if v>0:
                    assert 2*g>t
                    assert 48*(f-split(t,C-3,g))>=g*v
            total+=1
    print("split and parity comparisons",total)


def pair_audit():
    # U and V are exclusive sets of outer neighbours. a,b count exclusive
    # neighbours in the core. The direction with u >= v suffices.
    total=0
    for g in range(2,11):
        for u in range(g+3):
            for v in range(min(g,u+1)):
                ext=max(0,g*(u+v)-4*u*v,g*u-u*v)
                for a,b in product(range(10),repeat=2):
                    charge=ext+a*(g-v)+b*max(0,g-u)
                    # 24*g*(g+2) times the unscaled inequality
                    Y=2*(u-v)+a-b
                    H=g+2
                    W=(a+b)*g+a*b
                    assert 8*charge<=4*g*g+Y*Y+4*W
                    assert 24*H*charge<=8*g*H*H+7*g*H*(a+b)+6*g*Y*Y+12*H*W
                    total+=1
    print("same-side local estimates",total)

def direct():
    """Actual savings on all labelled three by three exterior supports
    with arbitrary contacts to two distinguished vertices on the other side.
    Work on one side at a time. For an exterior contact, preselect all
    opposite distinguished points. For an internal contact, all except its
    endpoint are preselected. This computes a one-sided savings maximum.
    """
    g=3
    I=range(g)
    masks=[{i for i in I if w>>i&1} for w in range(1<<g)]
    # lcm of the positive denominators for three rows
    scale=6
    total=0
    for S in product(masks,repeat=g):
        T=[{i for i in I if y in S[i]} for y in I]
        ext=ext_upper=0
        for i in I:
            for x in S[i]:
                available=set(I)-T[x]
                def saved(rows):
                    extra=set().union(*(S[h] for h in rows))-S[i]
                    return len(rows)-len(extra)
                ext+=max(saved(rows) for rows in masks if rows<=available)
                for j in available:
                    ext_upper+=max(0,scale-sum(scale//len(T[z]-T[x]) for z in S[j]-S[i]))
        assert scale*ext<=ext_upper
        # Verify the analogous allocation for each possible internal column.
        ins=[]
        for L in masks:
            value=bound=0
            for i in L:
                def save(rows):
                    extra=set().union(*(S[h] for h in rows))-S[i]
                    return len(rows)-len(extra)
                value+=max(save(rows) for rows in masks if not L&rows)
                bound+=sum(max(0,g-len(S[j]-S[i])) for j in I if j not in L)
            assert g*value<=bound
            ins.append((value,bound))
        for a,b in product(range(len(masks)),repeat=2):
            D=(masks[a],masks[b])
            y=[2*len(S[i])+sum(i in L for L in D) for i in I]
            upper=0
            for i,j in combinations(I,2):
                u,v=sorted((len(S[i]-S[j]),len(S[j]-S[i])),reverse=True)
                if v>=g:continue
                r=sum(i in L and j not in L for L in D)
                s=sum(j in L and i not in L for L in D)
                d=y[i]-y[j]
                H=g+2
                upper+=8*g*H*H+7*g*H*2+6*g*d*d+12*H*((r+s)*g+r*s)
            assert 24*g*(g+2)*(ext+ins[a][0]+ins[b][0])<=upper
            total+=1
    print("direct one-side configurations",total)


if __name__=="__main__":
    if not __debug__ or sys.version_info<(3,10):
        raise RuntimeError("Use Python 3.10+ without -O")
    pair_audit()
    direct()
    algebra()
    rounding()
    for t,s,p in [(6,6,4),(15,15,10),(24,38,16),(24,40,16)]:
        n=mixed(t,s,p,check=True)
        F=max(split(t,s,i) for i in range(t+1))
        if t==24 and s==38:assert n==10848 and F==10825
        if t>=15:assert n>F
    print("Second-transition checks passed.")
