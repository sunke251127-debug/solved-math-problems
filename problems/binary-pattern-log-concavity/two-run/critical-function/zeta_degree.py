"""Sharp algebraic degree bounds and modular Galois certificates for contact weights."""
from math import comb as C, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from zeta_value import Residual,small,solve,lookup
from column_value import poly,norm,pmul
from critical import critical

# Family, P, p, k, n, degree, primes. No factor degrees are taken on trust.
CASES=[
 ('col', 2,2,5,None,7, (17,41)),
 ('col', 30,30,3,42,6,(17,43,47)),
 ('env', 35,55,520,6144,713,(1579,1871,2089)),
 ('env', 56,56,300,3612,411,(823,1381,1493,1523)),
 ('env', 2623,2623,118,65960,169,(491,599,569,631)),
 ('env', 2624,2624,116,64872,165,(331,337,389)),
 ('env', 381289,381289,114,9262279,163,(419,439,521))]
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
def degree_bound(p,k,n):
    def m(i):return min(i//2,(n-1-2*i+2)//(p-2))
    return max(k+1+2*m(k+1),k+m(k)+m(k+2))
def bounds():
    tab=lookup()
    for start,d in [(35,713),(56,411),(2623,169),(2624,165)]:
        a=[(degree_bound(p,k,n),P) for P,p,k,n,x in tab.values() if P>=start]
        assert max(a)==(d,start)
        print('P >=',start,'in contact table through 2624: max degree bound',d)
    assert all(len(small(p,True)[2])<=6 for p in range(5,9))
    assert all(len(small(p,False)[2])<=8 for p in range(5,8))
    odds=[critical(p)[0] for p in (*range(1,5),*range(8,35))]
    print('long odd indices',*odds,flush=True)
    assert odds[:2]==[3,5] and max(odds)==59
def sub(h,g):
    return norm([(h[i] if i<len(h) else 0)-(g[i] if i<len(g) else 0)
                 for i in range(max(len(h),len(g)))])
def naive(P,p,k,n,col):
    N=n-1
    def A(i):
        return [sum(C(i-b-g,g)*P**(i-b-2*g) for b in range(2 if col else 1)
                    if i-b>=2*g) for g in range(i//2+1)]
    def B(i):
        return [sum(C(i-b-g,g)*(-1)**a*C(i-b-2*g,a)*C(N-(a+g)*p,2*i-1-b-2*g)
                 for b in range(2) for a in range(N//p-g+1)) for g in range(N//p+1)]
    x,y,w=map(B,range(k,k+3))
    a=pmul(A(k+1),A(k+1))
    if col:
        return sub(pmul([3],A(3),A(5),y,y),pmul([4],a,x,w))
    c=(k+1)*(k+3)
    return sub(pmul([(c-k-2)*u for u in a]+[(k+2)**2],y,y),pmul([c],a,x,w))

def certificate(kind,P,p,k,n,d,primes,exe):
    v=solve(P,kind,8)
    assert v.p==p and v.k==k and v.lengths==(() if n is None else (n,))
    if n is None:
        assert P==2
        a=[-65536,-188416,-215040,-123392,-37376,-5328,-120,9]
    else:
        a=poly(P,n-1) if kind=='col' else Residual(P,p,k,n).poly()
        assert naive(P,p,k,n,kind=='col')==a
    assert len(a)==d+1
    def at(z):
        t=0
        for w in a[::-1]:t=t*z+w
        return t
    assert at(v.lo)*at(v.hi)<0
    data=''
    for q in primes:
        assert prime(q) and a[-1]%q
        data+=' '.join(map(str,[q,d]+[x%q for x in a]))+'\n'
    out=run([str(exe)],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
    assert len(out)==len(primes)
    possible=(1<<(d+1))-1
    prim=prime(d)
    trans=False
    print(kind,P,'k',k,'n',n,'degree',d)
    for q,line in zip(primes,out):
        a0,*ds=map(int,line.split())
        assert q==a0 and sum(ds)==d and min(ds)>0
        mask=1
        for m in ds:mask|=mask<<m
        possible&=mask
        trans|=[j for j in ds if not j%2]==[2]
        prim|=any(d//2<j<d and prime(j) for j in ds)
        print(' ',q,ds)
    assert possible==(1<<d)+1 and prim and trans
    print(' full symmetric S'+str(d),flush=True)

def main():
    bounds()
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'degree.exe'
        run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)],check=True)
        for args in CASES:certificate(*args,exe)
    print('PASS 7 exact algebraic degrees and Galois groups')
if __name__=='__main__':
    if not __debug__:raise SystemExit("use assertions")
    main()
