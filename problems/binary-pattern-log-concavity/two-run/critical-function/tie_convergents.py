"""A finite continued-fraction proof for all possible column-3 ties.
Requires python-flint (integer arithmetic only) and g++ with __int128 for the full run.
No floating point is used in a proof decision. Smaller optional bit argument for tests.
"""
from array import array
from pathlib import Path
import sys,struct,tempfile,subprocess,time
from fractions import Fraction as Q
from critical100 import X0,Y0,bounds,diff,atzero
from tie_runge import BARRIER,F
from flint import fmpz as Z

S=1<<48
GUARD=128
def jet(A,B,w,final):
    # All coordinates scaled by D=2^w; fixed point monomials rounded down.
    D=Z(1)<<w
    def powers(a,n):
        out=[D,a]
        for _ in range(1,n):out.append((out[-1]*a)>>w)
        return out
    x,y=powers(A,14),powers(B,6)
    f=atzero(F)
    g=diff(f,0)
    polys=[f,g,diff(f,1),diff(g,0),diff(g,1)]
    if final:polys.extend([atzero(diff(F,2)),atzero(diff(diff(F,2),0))])
    mon={}
    out=[]
    for t in polys:
        assert sum(map(abs,t.values()))<2**60
        a=Z(0)
        for (i,j,k),c in t.items():
            assert i<=14 and j<=6 and k==0
            if (i,j) not in mon:mon[i,j]=(x[i]*y[j])>>w if i*j else x[i] if i else y[j]
            a+=mon[i,j]*c
        out.append(a)
    return out

def newton(bitcount):
    # final interval certificate does not rely on the convergence rate.
    X=X0[0]-Q(1,10**50),X0[1]+Q(1,10**50)
    Y=Y0[0]-Q(1,10**50),Y0[1]+Q(1,10**50)
    g=diff(F,0)
    for f,a,b in [(g,-1,1),(diff(F,1),-6000,-5900),(diff(g,0),169000,170000),
                  (diff(g,1),-65000,-64000),(diff(F,2),55000,56000),(diff(g,2),521000,522000)]:
        l,h=bounds(f,X,Y)
        assert a<l<=h<b
    for f in (diff(F,1),diff(g,0),diff(g,1),diff(F,2),diff(g,2)):
        for i in range(2):
            t=atzero(diff(f,i))
            assert sum(abs(c)*2**(u+j) for (u,j,v),c in t.items())<2**100
    def q(x,w):return (Z(x.numerator)<<w)//x.denominator
    w=195
    A=q(X0[0],w);B=q(Y0[0],w)
    while w<bitcount:
        n=min(bitcount,2*w-65)
        A<<=n-w;B<<=n-w;w=n
        f,u,l,uu,ul=jet(A,B,w,False)
        h=u*ul-uu*l
        A+=((u*l-f*ul)<<w)//h
        B+=((f*uu-u*u)<<w)//h
        if w>=100000:print('Newton bits',w,flush=True)
    assert q(X[0],w)<A<q(X[1],w) and q(Y[0],w)<B<q(Y[1],w)
    f,u,l,uu,ul,v,uv=jet(A,B,w,True)
    assert max(abs(f),abs(u))<2**110
    assert -6000<<w<l<-5900<<w and 169000<<w<uu<170000<<w
    # beta=-1/2 - (F_uv*F_l-F_ul*F_v)/(F_uu*F_l).
    beta=-(Z(1)<<(w-1))-(((uv*l-ul*v)<<w)//(uu*l))
    assert -(Z(1)<<w)//10 <beta< -(Z(1)<<w)//20
    print('PASS dyadic root and shift; bits',w,'residual bit lengths',abs(f).bit_length(),abs(u).bit_length(),flush=True)
    return A,beta

def prod(L,R):
    a,b,c,d=L
    e,f,g,h=R
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def advance(M,A,B,s):
    a,b,c,d=M
    return (s*(d*A-b*B),s*(a*B-c*A))

def stream(A,B,k,qs):
    # Candidate digits only; the final full matrix certifies every quotient.
    t=max(0,int(A.bit_length())-2*k-180)
    A>>=t;B>>=t
    l=len(qs)
    if k<1900:
        u,v=int(A),int(B)
        a,b,c,d=1,0,0,1
        while a.bit_length()<=k:
            x,h=divmod(u,v)
            assert 1<=x<1<<28
            qs.append(x)
            u,v=v,h
            a,b,c,d=a*x+b,a,c*x+d,c
        mat=tuple(map(Z,(a,b,c,d)))
        return (mat,l,len(qs),None,None)
    L=stream(A,B,k//2,qs)
    u,v=advance(L[0],A,B,(-1)**(len(qs)-l))
    assert u>v>0
    R=stream(u,v,k-int(L[0][0].bit_length())+1,qs)
    return prod(L[0],R[0]),l,len(qs),L,R

def mod(z,w):
    return z-((z>>w)<<w)
def rotations(node,qs,u,v,prec,out):
    mat,l,r,left,right=node
    w=int(mat[0].bit_length())+GUARD
    assert w<=prec and 0<=u<Z(1)<<prec and 0<=v<Z(1)<<prec
    u>>=prec-w;v>>=prec-w
    if left is None:
        a,b=int(u),int(v)
        m=(1<<w)-1
        for j in range(l,r):
            a,b=(a*qs[j]+b)&m,a
            out.append(a>>(w-48))
        return
    rotations(left,qs,u,v,w,out)
    a,b,c,d=left[0]
    a0,b0=mod(a*u+c*v,w),mod(b*u+d*v,w)
    rotations(right,qs,a0,b0,w,out)

def confirm(B):
    assert 100<=B<=BARRIER and sys.byteorder=='little'
    target=B+2400
    w=2*target+1024
    A,beta=newton(w)
    D=Z(1)<<w
    qs=array('I')
    tree=stream(A,D,target,qs)
    n=len(qs)
    a,b,c,d=tree[0]
    assert c.bit_length()>B+2300 and a.bit_length()<=target+50
    assert a*d-b*c==(-1)**n
    for t in (-1,1):
        u,v=advance(tree[0],A+(Z(t)<<130),D,(-1)**n)
        assert u>v>0
    assert qs[0]==1 and n>=70 and max(qs)<1<<28 and min(qs)>=1
    assert n<100000000
    print('PASS common continued-fraction prefix',n,'digits, last denominator bits',c.bit_length(),
          'largest digit',max(qs),flush=True)
    d=array('Q')
    rotations(tree,qs,Z(0),mod(beta,w),w,d)
    assert len(d)==n and qs.itemsize==4 and d.itemsize==8
    # The enclosure for gamma is checked directly in tie_jets.
    import tie_jets as j
    t=j.check(3)[0][2]
    lo=Q(-258966518245110056032184,10**24)
    hi=lo+Q(1,10**24)
    assert lo*j.D<=t[0]<=t[1]<=hi*j.D
    g=(lo*S)//1
    assert g<=lo*S<hi*S<g+2
    print('phase data',n,'gamma units 2^-48',g,flush=True)
    with tempfile.TemporaryDirectory() as folder:
        exe=Path(folder)/'scan.exe'
        src=Path(__file__).with_suffix('.cpp')
        data=Path(folder)/'phases.bin'
        with data.open('wb') as f:
            f.write(struct.pack('<Iq',n,g))
            qs.tofile(f);d.tofile(f)
        subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        subprocess.run([str(exe),str(data)],check=True)
    print('PASS column 3, 2^60 through 2^'+str(B),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit("use assertions")
    t=time.monotonic()
    confirm(int(sys.argv[1]) if len(sys.argv)>1 else BARRIER)
