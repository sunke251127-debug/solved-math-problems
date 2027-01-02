"""Dyadic derivative probes, rational order comparisons, sharp component count."""
from fractions import Fraction as Q
from math import ceil,floor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
from frontier_exact import center,baseline
from check_single_local import V,compile_local

ROOT=Path(__file__).resolve().parent
def ref(k,y):
    # T and j-2*Euler(C_j)/C_j
    j=k+1-k%2
    a,b,c,d=1,1,0,0
    n,m=y.numerator,y.denominator
    for i in range(2,j+1):
        h=m if i%2==0 else 1
        a,b,c,d=b,b*h+a*n,d,d*h+(a+c)*n
    q=Q(j+1,j+2)
    T=Q((j+1)*n**j,m*b*b)
    assert q*(1-T)<Q(k+1,k+2)
    return q*T,j-2*Q(d,b)
def check(k,x,y,sign,line):
    h,i,j,*r=line.split()
    assert h=="P" and int(i)==k and int(j)==sign
    l,u,c,d,g=map(int,r)
    w=Q(46 if k<96 else 23,1000)
    r=Q(1,10000 if k<96 else 100000)
    Y=Q(y,10**9);X=Q(x,10**8)
    assert Q(19,100)*k<X<Q(22,100)*k
    n,m,_=center(k,0,x,Y,10**8)
    assert abs(Q(n,m)-baseline(k,Y)[0])<Q(3,10**12)
    L=Y-(r if sign==1 else w)
    H=Y+(w if sign==1 else r)
    assert Q(561,8)<L<H<200
    a,b=ref(k,L);e,f=ref(k,H)
    assert 0<a<e and b>f>=1
    rl,rh=a*f/H,e*b/L
    low,high=Q(l,10**10)-rh,Q(u,10**10)-rl
    if sign<0:low,high=-high,-low
    assert 0<low<high and 0<c<d
    s,t=floor(Q(c,10**6)/high),ceil(Q(d,10**6)/low)
    G=Q(g,10**10)
    assert t*V+r<w and 0<G<Q(1,500)
    assert Q(3,10**12)+G**2/70+G*V/k+130*(V/k)**2<r*low,(k,sign,low,G)
    if sign<0:s,t=-t,-s
    print("entry" if sign>0 else "exit",k,y,"slopes",s,t,"error",r)
    return Y,s,t,r

def prove(data,points):
    rows=[tuple(map(int,a.split())) for a in data.splitlines()]
    assert [s[0] for s in rows]==list(range(88,116))
    p=points.splitlines()
    assert len(p)==2*len(rows)
    U={};W={}
    for i,(k,x,y,u,v) in enumerate(rows):
        U[k]=check(k,x,y,1,p[2*i])
        W[k]=check(k,u,v,-1,p[2*i+1])
    # The full order for 114..383 is already proved (the 114,116 pair
    # uses the separate lattice comparison). Only mixed pairs use the
    # coarse common bounds from effective_probes.py.
    prior={}
    for s in (ROOT/"frontier_seeds.txt").read_text().splitlines():
        k,_,a,*_=map(int,s.split())
        if k>383:continue
        prior[k]=(Q(a,10**9),5387,5577,Q(1,100000))
        if k>=116:U[k]=prior[k]
        else:assert U[k][0]==prior[k][0]
    def before(x,y):
        a,_,b,c=x
        u,v,_,w=y
        return a+c+w+max(0,b-v)*V<u
    def lt(i,j):
        if min(i,j)>=114:return U[i][0]<U[j][0]
        return before(U[i],U[j])
    assert all(lt(i,i+2) for i in range(116,382))
    for k in range(88,114):
        assert lt(k+2,k)
        assert before(W[k],W[k+2])
    for k in range(88,116,2):
        assert lt(k,k+1) and before(W[k+1],W[k])
        if k<114:assert before(W[k],W[k+3])
    assert lt(117,115) and lt(117,119)
    assert before(U[92],(Q(72868,1000),0,0,0))
    assert before((Q(7295,100),0,0,0),U[93])
    for j in range(88,116):
        assert before(U[j],(Q(175,2),0,0,0)) and before((Q(175,2),0,0,0),W[j])
    prefix=[114,116,118,112,120,110,122,117,124,115,119,108,113,121,126,123,111]
    assert sorted(prefix)==[k for k in range(108,127) if k not in (109,125)]
    for a,b in zip(prefix,prefix[1:]):assert lt(a,b),(a,b)
    # No outside entry precedes the last event in prefix.
    for k in (106,109,125,128):assert lt(prefix[-1],k)
    counts=[];active=set()
    for k in prefix:
        active.add(k)
        counts.append(sum(j-1 not in active for j in active))
    assert max(counts)==7 and [i for i,c in enumerate(counts) if c==7]==[6,8]
    print("events",*prefix);print("components",*counts)
    # After this prefix the odd interval always comes within 5 units
    # of each end of the even interval until all cutoffs fail.
    for i in range(88,108,2):assert lt(i+5,i),(i,i+5)
    for i in range(126,146,2):assert lt(i-5,i)
    print("PASS 56 roots, parity intervals, 7 components, fixed density split 92/93")
    return U,W

def main():
    data=(ROOT/"single_seeds.txt").read_text()
    with TemporaryDirectory() as d:
        exe=Path(d)/("ord.exe" if os.name=="nt" else "ord")
        compile_local(exe)
        r=run([str(exe),"points"],input=data,capture_output=True,text=True)
        if r.returncode:print(r.stderr);r.check_returncode()
        prove(data,r.stdout)
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main()
