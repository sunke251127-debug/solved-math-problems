"""Exact fixed-cutoff envelope for centers with a constant middle count."""
from fractions import Fraction as Q
from math import comb
from finite import CASES
from flat import ok,fail
from tails354 import odd

def factors(p,k,i=1):
    e,h,t=CASES[i]
    m=2*k+h+t
    hits=max(0,k+h-2-e)*(m-3-e)+e*max(0,k+h-2)
    n=m+p-3
    den=comb(n,m)**2
    return (k+1)*(den-comb(n,m-2)*comb(n,m+2)),(k+1)*hits*comb(n,m+2),den

def line(p,k,i=1):
    A,B,D=factors(p,k,i)
    return Q(A,D),Q(B,D)

def big():
    def v(k):
        f=[]
        a,b,d=factors(5,k)
        f.append(a-k*b-d)
        for i in range(4):
            A,B,D=factors(5,k,i)
            R,S,T=factors(5,k+1,i)
            f.extend([R*D-A*T,B*T-S*D])
            if i!=1:f.extend([b*D-B*d,(A-k*B)*d-(a-k*b)*D])
        return f
    assert all(ok(list(z)) for z in zip(*(v(k) for k in range(8,18))))
    print("PASS p=5 line order, k>=8")
def selected(P,K):
    if P==4 and K in [6,7]:return list(range(K,8))
    if P==5 and K in [4,5,6,7]:return list(range(max(5,K),8))
    if P==6 and K>=4:return [K]
    if P==7 and K in [4,6]:return [K]
    return []

def integer_lower(P,j,K,a,b):
    def fail_at(z):return a-b*z<min(Q(K+1,K+2),odd(P,j,z))
    hi=1
    while not fail_at(hi):hi*=2
    lo=hi//2
    while lo+1<hi:
        t=(lo+hi)//2
        if fail_at(t):hi=t
        else:lo=t
    assert not fail_at(lo) and fail_at(lo+1)
    return lo

def finite():
    for P in range(3,8):
        for K in range(1,15 if P>=6 else 8):
            j=K+1-K%2
            winners=selected(P,K)
            keep=[(max(5,P),k,1) for k in winners]
            active={}
            for p in range(max(5,P),8):
                for k in range(max(2,K),9 if p==5 else 15):
                    for i in range(4):
                        if not fail(p,P,k,i,1):continue
                        a,b=line(p,k,i)
                        assert (j-1)*(j+3)*P**2*b < 12*(a-Q(j+1,j+2))
                        if (j+2)*P**2*b<=4:continue
                        l=integer_lower(P,j,K,a,b)
                        active[p,k,i]=l
                        if (p,k,i) not in keep:
                            assert any(B>=b and A-B*l<a-b*l for A,B in [line(*t) for t in keep]),(P,K,p,k,i)
            if not active:
                assert not keep
                continue
            assert all(t in active for t in keep)
            assert all(active[t]>active[keep[0]] for t in active if t!=keep[0])
            prev=active[keep[0]]+1;s=[]
            for u,v in zip(keep,keep[1:]):
                a,b=line(*u)
                c,d=line(*v)
                w=(c-a)/(d-b)
                assert d>b and w>prev and active[v]+1<w
                prev=w;s.append(str(w))
            print("P",P,"K",K,"winning scores",winners,"first root floor",active[keep[0]],"switches",s)
    print("PASS fixed cutoffs and all active straight lines")

def global_flat():
    for P in [3,4,5]:
        def root(k):
            a,b=line(5,k)
            return integer_lower(P,k+1-k%2,k,a,b)
        ks=[k for k in range(8,1025) if fail(5,P,k,1,1)]
        x=min((root(k),k) for k in ks[:70])
        while ks:
            k=ks.pop()
            a,b=line(5,k)
            if a-b*(x[0]+1)<=1:
                ks.append(k)
                break
        assert ks and ks[-1]<1024
        cand=sorted((root(k),k) for k in ks)
        assert cand[0][0]+1<cand[1][0]
        if P==4:assert cand[0][0]+1<1181
        if P==5:assert cand[0][0]>281
        print("P",P,"K>=8 first flat border",cand[:2],"checked through",ks[-1])
if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    big()
    finite()
    global_flat()
