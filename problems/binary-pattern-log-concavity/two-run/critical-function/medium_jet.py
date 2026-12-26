"""Taylor polynomials in (x,y,w)=(10(u-U),(lambda-70.14)/2.25,2623v).
Standalone integer construction. The optional file dump is only for diagnostics.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import comb
import sys
import edge_jet as e

P=2623
M=56
S=2**192
U={114:Q('24.292'),116:Q('24.716'),118:Q('25.139')}
L=Q('70.14')
D=20000*P
H=Q(1,10)
J=Q(9,4)
def make(k):
    e.D=D;e.V=D//P;e.R=8;e.M=M;e.S=S;e.stir.cache_clear()
    f,n,E=e.jet(k,int(U[k]*D),int(L*D),int(H*D),int(J*D))
    assert len(f)<=comb(M+3,3)
    er=[E(i) for i in range(3)]
    print("Jet",k,"digits",M,"size",len(f),"relative error units 1e-30",
        *[-(-z*10**30//n) for z in er],flush=True)
    return f,n,er
def path(k):return Path(__file__).parent/"exploration"/("medium-%d.tsv"%k)
def dump(k):
    f,n,E=make(k)
    path(k).parent.mkdir(exist_ok=True)
    with path(k).open("w",encoding="ascii") as z:
        print(n,*E,file=z)
        for (i,j,h),v in f.items():print(i,j,h,v,file=z)
def read(k):
    with path(k).open(encoding="ascii") as z:
        n,*E=map(int,next(z).split())
        f={}
        for line in z:
            i,j,h,v=map(int,line.split())
            f[i,j,h]=v
    return f,n,E
if __name__=="__main__":
    for k in (map(int,sys.argv[1:]) if len(sys.argv)>1 else U):
        dump(k)
