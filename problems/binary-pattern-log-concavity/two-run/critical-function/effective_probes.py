"""Finite lattice contact brackets from fixed probes, independent rational comparisons."""
from fractions import Fraction as Q
from math import isqrt,ceil,floor
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import os
from frontier_exact import baseline,gap
ONE=10**9
V=Q(1,381288)
delta=Q(1,100000)
def dref(k,y):
    # Bounds for -D' in the small contact strip
    lo=y-delta
    hi=y+Q(16,1000)
    j=k+1-k%2
    odd=k<134 or k%2
    def T(z):
        D,h=baseline(k,z)
        assert (h<0 if odd else h>0)
        O=h+Q(k+1,k+2)
        return (1-O/Q(j+1,j+2))/(j+1)
    x,t=T(lo),T(hi)
    assert 0<x<t
    if not odd:return 0,0
    def rt(z):return Q(isqrt(z.numerator*10**24//z.denominator),10**12)
    a=rt(1+4*lo)
    b=rt(1+4*hi)+Q(1,10**12)
    assert Q(89,100)**(j+1)<Q(1,10**5)
    A=(j+1)/(hi*b)-1/(lo*(4*lo+1))
    B=(j+1)*Q(10001,10000)/(lo*a)-1/(hi*(4*hi+1))
    f=Q((j+1)**2,j+2)
    assert 0<A<B
    return f*x*A,f*t*B
def prove(lines,rows):
    assert [int(s.split()[1]) for s in lines]==list(range(114,384))
    assert [s[0] for s in rows]==list(range(114,385))
    L={};U={};z={}
    for r,line in zip(rows,lines):
        k,u,y,_,_=r
        h,j,m,n,p,q,g=line.split()
        assert h=="probe" and k==int(j)
        z[k]=Q(y,ONE)
        a,b=dref(k,z[k])
        lo=Q(int(m),10**10)-b
        hi=Q(int(n),10**10)-a
        assert Q(1,1000)<lo<hi<Q(1,400)
        assert 0<int(p)<int(q)
        L[k]=floor(Q(int(p),10**6)/hi)
        U[k]=ceil(Q(int(q),10**6)/lo)
        assert 5000<L[k]<U[k]<6000 and U[k]*V+delta<Q(16,1000)
        assert 0<int(g)*k*100000<75*10**11
        assert Q(3*k,16)+1<Q(u,10**8)<Q(31*k,128)-1
        assert Q(561,8)<z[k]-delta and z[k]+Q(16,1000)<Q(721,10)
        print(line,"slope",L[k],U[k])
    print("common slope range",min(L.values()),max(U.values()),"max width",max(U[k]-L[k] for k in L))
    g=Q(75,100000)
    assert g*383/50<Q(6,1000)
    assert Q(5,10**12)+g*g/100+g*V/114+100*(V/114)**2<delta/1000
    assert Q(1,10000)+Q(775,1000)*Q(11,10000)-383**2*Q(1,10**6)**2/100>0
    count=0;down=[];margin=100
    for K in range(114,384):
        # next high column 384 exceeds all 270 brackets
        assert z[K]+delta+max(0,U[K]-5500)*V<Q(71992,1000)
        for k in range(K+1,384):
            if (K,k)==(114,116):continue # separate crossing at 381289
            lower=z[k]-z[K]-2*delta+min(0,L[k]-U[K])*V
            upper=z[k]-z[K]+2*delta+max(0,U[k]-L[K])*V
            if lower>0:
                margin=min(margin,lower)
                continue
            assert upper<0,(K,k,float(lower),float(upper))
            margin=min(margin,-upper)
            if k==K+1:down.append(K)
            assert gap(k,K,int(z[k]*ONE))-Q(16,10**7)>(-lower)/400
            count+=1
    for K in range(114,384):
        J=K+int(K in down)
        for k in range(K,384):
            if k==J or (J,k)==(114,116):continue
            assert z[k]-z[J]-2*delta+min(0,L[k]-U[J])*V>0
    assert count==25 and down==list(range(115,140,2))
    print("PASS slope brackets, 383/384 overlap, crossing pairs",count,"downsteps",down)
    print("PASS separated pairs other than (114,116), gap >",floor(margin*10**8),"units 1e-8")
def verify():
    src=Path(__file__).resolve().parent
    seeds=(src/"frontier_seeds.txt").read_text()
    with TemporaryDirectory() as d:
        exe=Path(d)/("shape.exe" if os.name=="nt" else "shape")
        flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":flags.append("-Wl,--stack,33554432")
        run(flags+[str(src/"effective_local.cpp"),"-o",str(exe)],check=True)
        p=run([str(exe)],input=seeds,text=True,capture_output=True)
        if p.returncode:print(p.stderr);p.check_returncode()
    prove(p.stdout.splitlines(),[tuple(map(int,s.split())) for s in seeds.splitlines()])
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify()
