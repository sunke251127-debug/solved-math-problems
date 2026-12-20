"""Rational polynomial approximations with a posteriori derivative bounds for G.
No reference term is included. Directions I, k=114,116 and p>=381289.
"""
import edge_jet as e
from edge_contacts import CENTERS
from fractions import Fraction as Q
from math import comb

O=e.O
S=1<<210
DEG=16
ORDER=7
R=38
H,J,V=Q(1,100),Q(16,1000),Q(27,10**7)
SCALES=(H,J,V)
P=381289
def centers(k):
    return tuple(Q(int(Q(x)*10**15),10**15) for x in CENTERS[k])
def terms(d):
    for l in range(d+1):
        for x in range(l+1):
            for y in range(l-x+1):yield x,y,l-x-y

def division(f,g,degree):
    assert g[O]>0
    t={}
    for i in terms(degree):
        h=S*f.get(i,0)
        for j,u in t.items():
            h-=u*g.get((i[0]-j[0],i[1]-j[1],i[2]-j[2]),0)
        t[i]=h//g[O]
    return t

def approximation(k,origin=None):
    U,L=centers(k) if origin is None else origin
    X,Y=(int(u*10**15) for u in (U,L))
    e.D=10**15;e.M=DEG;e.R=R;e.V=int(V*e.D);e.stir.cache_clear()
    B=e.rows(k,X,Y,int(H*e.D),int(J*e.D))
    b0=B[1][0][O]
    assert b0>0
    rad=max(m for _,m in B)
    b=[{i:t*S//b0 for i,t in p.items()} for p,_ in B]
    # Errors in the norm of every mixed derivative through order 2
    # on the unit cube. Smaller orders are bounded by this same expression.
    E=Q(rad*(DEG+1)**2,b0*R**(DEG+1))+Q(comb(DEG+3,3)*DEG**2,S)
    def norm(a):return sum(max(1,sum(i)**2)*abs(t) for i,t in a.items())
    bnorm=Q(max(map(norm,b)),S)
    e.M=2*DEG+ORDER
    g=e.mult(b[1],b[1])
    f=e.plus((k+1,g),(-k-1,e.mult(b[0],b[2])))
    t=division(f,g,ORDER)
    prod=e.mult(t,g)
    r=e.plus((S,f),(-1,prod))
    # With E uniform through order two, product rules cost at most 4.
    eg=4*E*(2*bnorm+E)
    ef=2*(k+1)*eg
    er=Q(norm(r),S**3)+ef+4*Q(norm(t),S)*eg
    if origin is not None:print('abs residual, product rounding in units 1e-22',-(-Q(norm(r),S**3)*10**22//1),-(-(ef+4*Q(norm(t),S)*eg)*10**22//1),flush=True)
    gm=Q(2*g[O]-e.norm(g),S*S)-eg
    if gm<=0:
        # Verify an approximate reciprocal h of the middle row, then square.
        h=division({O:S},b[1],min(ORDER,12))
        q=e.plus((1,e.mult(h,b[1])),(-S*S,{O:1}))
        rmin=Q(S*S-e.norm(q),S*e.norm(h))-E
        assert rmin>0
        gm=rmin*rmin
        print("lower g in units 1e-7",gm*10**7//1,"g norm",Q(norm(g),S*S)//1,flush=True)
    assert gm>0
    # r/g and its first and second derivatives, via g*(r/g)=r
    g1=Q(norm(g),S*S)+eg
    e0=er/gm
    e1=(er+e0*g1)/gm
    e2=(er+(e0+2*e1)*g1)/gm
    return t,(e0,e1,e2)

def bound(t,err,*axes,at=()):
    for h in axes:t=e.diff(t,h)
    center=rad=0
    for a,b in t.items():
        c=b
        for j,x in enumerate(at):
            if x!=None:c*=x**a[j]
        if any(d and (j>=len(at) or at[j]==None) for j,d in enumerate(a)):
            rad+=abs(c)
        else:center+=c
    r=Q(rad,S)+err[len(axes)]
    d=Q(1)
    for h in axes:d*=SCALES[h]
    return (Q(center,S)-r)/d,(Q(center,S)+r)/d
def out(s,a,b):
    print(s,a*10**10//1,-(-b*10**10//1),"units 1e-10",flush=True)
def check(k,origin=None):
    t,err=approximation(k,origin)
    print("Column",k,"absolute derivative error in scaled coordinates <=",-(-err[2]*10**20//1),"e-20")
    for name,ax in [("G",()),("Gu",(0,)),("Gl",(1,)),("Gv",(2,)),("Guu",(0,0)),("Gul",(0,1)),("Guv",(0,2)),("Gll",(1,1))]:
        out(name,*bound(t,err,*ax))
    for s in [-1,1]:
        out("Gu("+str(s)+")",*bound(t,err,0,at=(s,)))
    return t,err
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    for k in (114,116):check(k)
