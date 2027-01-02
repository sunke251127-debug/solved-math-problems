"""Exact capacity certificates for p=4 using angle ordering."""
from math import factorial
from functools import lru_cache
from p4order import SIZES,mean
from order354 import D,test
from smooth95 import derivative
from fractions import Fraction as Q
import regular as reg

H=132
B=24
MARK=80

@lru_cache(None)
def upper(m):
    den=7*(m+1)
    b=den**9*factorial(9)
    result=[]
    for j in range(1,m+1):
        a=11*j
        # 22/7 > pi. The degree-nine Taylor upper bound is increasing
        # up to pi/2. For j<=m<=4H+155 its argument is <=pi/2.
        assert Q(a,den)<Q(15707,10000)
        v=sum((-1)**k*(factorial(9)//factorial(2*k+1))*a**(2*k+1)*den**(8-2*k)
              for k in range(5))
        result.append(min(D,(D*v*v+b*b-1)//(b*b)))
    assert result==sorted(result)
    return tuple(result)

def cover(q,h,marked):
    m=q*H+h
    # Removing two arbitrary marked coordinates is dominated by
    # removing the two smallest coordinates from the sorted upper list.
    X=list(upper(m)[2*marked:])
    todo=[(MARK,B-2)] if marked else []
    u=h-B*marked
    while u:
        a=max(i for i in SIZES if i<=u)
        todo.append((mean(a),a))
        u-=a
    for cap,b in sorted(todo):
        assert sum(X[:b])<=b*cap,("small",q,h,marked,b)
        j=0
        while j+b<len(X) and sum(X[j+1:j+1+b])<=b*cap:j+=1
        X=X[:j]+X[j+b:]
    assert len(X)==q*H
    slack=H*mean(H)-max(sum(X[j::q]) for j in range(q))
    assert slack>=0,("load",q,h,marked,slack)
    return slack
def assign():
    assert D==1416 and H==max(SIZES)
    for q in range(1,5):
        for b in range(2):
            s=min(cover(q,h,b) for h in range(b*B,b*B+H))
            print("q",q,"marked",b,"minimal margin",s,flush=True)
    # For q>=5 retain the ranks selected for q=4, then round-robin.
    assert 708*(5*H+H+B-1)+5*1416 <= 5*H*mean(H)
    reg.CAP=354
    reg.block.cache_clear()
    for a in range(2):derivative(4,1,a,1,1)
    print("PASS packing and derivative")
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    assign()
    for odd in [0,1]:
        assert not test(4,B,MARK,100,odd,True)
        print("PASS marked",odd,flush=True)
