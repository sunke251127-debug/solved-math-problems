"""Exact cutoff, deficit, optimal lengths and counterexample interval.
Domain: P>=2623, rational 0<=z<=H(P), or omit --z for just critical roots.
Examples:
 python -B -S layers.py 2623 2792 372913 381289 --digits 8
 python -B -S layers.py 381289 --z cap --last-p
 python -B -S layers.py 381289 --z 10198583494458 --K 115
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import lru_cache
import json
from medium_jet import U
from zeta_value import floor,ceil,interval,finite,mass,scaled,rows

def cap(P):return Q("70.136221")*P*P+5477*P+301000
def active(P):
    assert P>=2623
    if P==2623:return (118,116)
    if P<=2792:return (116,118)
    if P<=372912:return (116,)
    if P<=381288:return (116,114)
    return (114,116)

def reference(P,k,z):
    j=k+1-k%2
    a,b=z.numerator,z.denominator
    c=scaled(mass(P,j),a,b)
    return min(Q(k+1,k+2),Q(j+1,j+2)*(1-Q((j+1)*a**j,b*c*c)))

@lru_cache(maxsize=4096)
def counts(k,p,N):
    return tuple(rows(N+1,p,i) for i in (k,k+1,k+2))
def gap(p,k,N,z):
    a,b=z.numerator,z.denominator
    x,y,t=(scaled(f,a,b) for f in counts(k,p,N))
    assert y>0
    return Q((k+1)*(y*y-x*t),y*y)

def first(lo,hi,pred):
    # The value at hi is either true or a right sentinel.
    while lo<hi:
        mid=(lo+hi)//2
        if pred(mid):hi=mid
        else:lo=mid+1
    return lo

def layer(P,k,z,p=None,*,lengths=True):
    """One actual p, reference cutoff P and K=k. 'winners' lists minimizers
    of the layer if they attain or pass D; 'bad' lists strict interval ends.
    All public length values include the terminal bit.
    """
    p=P if p is None else p
    assert 2623<=P<=p and 0<=z<=cap(P) and k>=1
    D=reference(P,k,z)
    if k not in active(P) or k not in active(p) or z<p*(Q("70.125")*p+5400):
        return D,(),()
    L=ceil(p*(U[k]-Q("0.04")));R=floor(p*(U[k]+Q("0.04")))
    @lru_cache(None)
    def F(t):return gap(p,k,t,z)
    n=first(L,R,lambda i:F(i)<=F(i+1))
    g=F(n)
    if g>D:return D,(),()
    assert L<n<R
    wins=(n+1,n+2) if g==F(n+1) else (n+1,)
    if g==D or not lengths:return g,wins,()
    l=first(L,n,lambda i:F(i)<D)+1
    r=first(n,R+1,lambda i:F(i)>=D)
    assert L+1<l<=wins[0]<=wins[-1]<=r<R+1
    assert F(l-2)>=D>F(l-1) and F(r-1)<D<=F(r)
    return g,wins,(l,r)
def last_layer(P,k,z):
    if k not in active(P):return None
    D=reference(P,k,z)
    stop=first(P,ceil(Q(103*P,100)),lambda p:layer(P,k,z,p,lengths=False)[0]>=D)
    return stop-1 if stop>P else None

def report(P,digits,K=None,z=None,last=False):
    if P<2623 or digits<0 or (K is not None and K<1):raise ValueError("requires P>=2623, K>=1, digits>=0")
    H=cap(P)
    out=dict(P=P,cap=str(H),contacts=[])
    for k in active(P):
        r=finite(P,digits,k)
        assert r.lo<H
        out["contacts"].append(r.data(digits))
    if K is not None:
        out["K"]=K
        out["all_cutoffs_from_K"]=next((row["bracket"] for row in out["contacts"] if row["k"]>=K),"> cap")
    if z is not None:
        z=H if z=="cap" else Q(z)
        if not 0<=z<=H:raise ValueError("z outside proved strip [0,H(P)]")
        out["z"]=str(z)
        out["single_cutoffs"]=[]
        for k in ((K,) if K is not None else active(P)):
            D=reference(P,k,z)
            g,w,b=layer(P,k,z)
            item=dict(K=k,strict_failure=g<D,attained_lengths=w,bad_n_at_P=b,
                      Gamma=interval(g,g,digits),deficit=interval(D-g,D-g,digits))
            if last:item["last_strict_p"]=last_layer(P,k,z)
            out["single_cutoffs"].append(item)
    return out

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("P",type=int,nargs="+")
    ap.add_argument("--digits",type=int,default=12)
    ap.add_argument("--K",type=int)
    ap.add_argument("--z",help="integer, fraction, decimal, or cap")
    ap.add_argument("--last-p",action="store_true")
    a=ap.parse_args()
    for p in a.P:print(json.dumps(report(p,a.digits,a.K,a.z,a.last_p)),flush=True)
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main()
