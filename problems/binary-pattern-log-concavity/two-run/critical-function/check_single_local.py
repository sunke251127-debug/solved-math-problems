"""Single-cutoff local proof. Rational arithmetic after outward-rounded bounds."""
from fractions import Fraction as Q
from functools import lru_cache
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
from tempfile import TemporaryDirectory
from pathlib import Path
import os,sys

V=Q(1,381288)
@lru_cache(maxsize=512)
def odd(j,a):
    # L_j=4^j C_j(1,a/16), e_j=Euler derivative of L_j.
    c,d,e,f=1,4,0,0
    for _ in range(2,j+1):
        c,d,e,f=d,4*d+a*c,f,4*f+a*(c+e)
    return Q((j+1)*a**j,d*d),j-2*Q(f,d)
def ref(k,m,n):
    j=k+1-k%2
    q=Q(j+1,j+2)
    t,u=odd(j,2*m);s,v=odd(j,2*n);r,_=odd(j,m+n)
    assert 0<t<=r<=s and u>=v>=1
    assert q*(1-t)<Q(k+1,k+2)
    return q*(1-r),q*t*v*8/n,q*s*u*8/m
def phi(t):return (93055+t*(-21429+t*(4171+t*(-8118+t*3051))))/100000
def target(m,n):
    c=(Q(m+n,16)-120)/(Q(m+n,16)+120)
    a=(Q(m,8)-120)/(Q(m,8)+120)
    b=(Q(n,8)-120)/(Q(n,8)+120)
    assert Q(-27,100)<a<=c<=b<=Q(1,4)
    der=lambda t:21429-t*(8342+t*(-24354+t*12204))
    # -A'(z) is proportional to der(t)*(1-t)^2. It is positive and decreasing.
    # On [-.27,.25], der>19000 and its derivative is at most 3835.
    # Clear the eighths before forming the exact derivative ratio.
    assert 0 < m <= n
    def slope(t, i):
        return Q(der(t) * 240 * 64, 100000 * (960 + i)**2)
    return phi(c), slope(b, n), slope(a, m)

class Trial:
    def __init__(self,row):
        a,b,c,d,e,f,g,h,i,x,y,z=row.split()
        assert a=='T'
        self.k,self.m,self.n,self.x=map(int,(b,c,d,e))
        self.glo,self.ghi=Q(int(f),10**11),Q(int(g),10**11)
        self.l,self.h=Q(int(h),10**10),Q(int(i),10**10)
        self.vlo,self.vhi=Q(int(x),10**6),Q(int(y),10**6)
        self.s=Q(int(z),10**9)
        assert 0<self.glo<self.ghi<2 and 0<self.l<self.h<Q(3,1000)
        assert 0<self.vlo<self.vhi<23 and 0<=self.s<1
        self.width=Q(self.n-self.m,16)
        self.top=self.ghi+V*self.vhi+V*self.s/self.k+130*(V/self.k)**2
        self.bot=self.glo-self.s**2/70
    def compare(self,x,y,a,b):
        # Compare the entire minimum to a function with centre in [x,y]
        # and minus derivative in [a,b].
        assert a<=b
        error=self.width*max(abs(b-self.l),abs(a-self.h))
        return self.bot-y-error,self.top-x+error
    def endpoints(self):
        return self.bot+self.width*self.l,self.bot-self.width*self.h

def proof(k,lines):
    S,T=[],[]
    for line in lines.splitlines():
        if line.startswith('T '):
            w=Trial(line);assert w.k==k
            assert Q(19,100)<Q(w.x,1024*k)<Q(22,100)
            assert w.s<Q(4,100)
            T.append(w)
        else:
            a,b,c,d,f,g,h,i,j,t,x,y=line.split()
            assert a=='S' and int(b)==k
            assert int(f)-int(g)==(15*k+15)//16-3*k//4
            assert 350000<int(j)<int(t)<2600000
            assert 100000<int(x)<int(y)<2300000
            assert 2500000<int(h)<int(i)<29000000
            S.append((int(c),int(d),Q(int(h),10**10),Q(int(i),10**10),int(f)))
    for pairs in [[(a,b) for a,b,*_ in S],[(t.m,t.n) for t in T]]:
        assert pairs[0][0]==561 and pairs[-1][1]==1600
        assert all(x<y for x,y in pairs) and all(a[1]==b[0] for a,b in zip(pairs,pairs[1:]))
    roots=[[],[]]
    positive=Q(1)
    for w in T:
        m,n=w.m,w.n
        L,H,dl,dh,_=next(s for s in S if s[0]<=m and s[1]>=n)
        r,u,v=ref(k,m,n)
        x,y=w.compare(r,r,u,v)
        if k<88:
            assert x>0,(k,m,n,float(x))
            positive=min(positive,x)
        if k==115:
            C,a,b=target(m,n)
            assert w.compare(C,C,a,b)[1]<0
        if k>=116:
            if m>=584:assert y<0,(k,m,n,float(y))
            continue
        if k<88:continue
        if m==561:
            assert w.endpoints()[0]>ref(k,m,m)[0]
        if n==1600:
            assert w.endpoints()[1]>ref(k,n,n)[0]
        if n<=700:
            if x<=0<=y:
                assert v+Q(1,10000)<dl,(k,m,n,'left',float(v),float(dl))
                roots[0].append((m,n))
        elif m>=700:
            if x<=0<=y:
                assert u-Q(1,10000)>dh,(k,m,n,'right',float(u),float(dh))
                roots[1].append((m,n))
        if m<=700<=n:assert y<0
        # A strictly negative value at 87.5 separates the two crossings.
    if 88<=k<=115:
        for a in roots:assert a and all(x[1]==y[0] for x,y in zip(a,a[1:]))
        bracket=tuple((a[0][0],a[-1][1]) for a in roots)
        assert bracket[0][1]<700<bracket[1][0]
        seeds=list(map(int,Path(__file__).with_name("single_seeds.txt").read_text().splitlines()[k-88].split()))
        assert seeds[0]==k
        for index,sign in ((2,1),(4,-1)):
            y=Q(seeds[index],10**9)
            m=max(561,int(8*(y-Q(1,10))));n=int(8*(y+Q(1,10)))+1
            c,l,h=ref(k,m,n)
            A=min(s[2] for s in S if s[0]<n and m<s[1])
            B=max(s[3] for s in S if s[0]<n and m<s[1])
            assert (A-h if sign==1 else l-B)>Q(1,5000)
        print("K",k,"brackets /8",*bracket)
    elif k<88:
        print("K",k,"positive gap > units 1e-6",int(positive*10**6))
    return T,sum(x[-1] for x in S)
def compile_local(exe):
    flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
    if os.name=="nt":flags.append("-Wl,--stack,33554432")
    run(flags+[str(Path(__file__).with_name("single_local.cpp")),"-o",str(exe)],check=True)
def verify(jobs):
    with TemporaryDirectory() as d:
        exe=Path(d)/("band.exe" if os.name=="nt" else "band")
        compile_local(exe)
        def one(k):
            p=run([str(exe),str(k),str(k)],capture_output=True,text=True)
            if p.returncode:
                print(k,p.stderr,flush=True);p.check_returncode()
            return p.stdout
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            finish(pool.map(one,range(86,124)))
def finish(outputs):
    prev=None;gap=Q(1);num=probes=0
    for k,lines in enumerate(outputs,86):
        T,c=proof(k,lines)
        if prev is not None:
            assert len(T)==len(prev)
            for t,u in zip(T,prev):
                assert (t.m,t.n)==(u.m,u.n)
                g=t.compare(u.bot,u.top,u.l,u.h)[0]
                assert g>0,(k,t.m,t.n,float(g))
                gap=min(gap,g)
        num+=c;probes+=len(T);prev=T
    assert k==123
    print("PASS 86..123 boxes",num,"trials",probes,"adjacent gap > units 1e-6",int(gap*10**6))
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 4)
