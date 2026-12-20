"""A finite-jet obstruction to infinitely many ties between adjacent lengths.
Integer interval arithmetic throughout. F and its forward difference are
expanded about the certified critical pair, *not* a floating-point guess.
"""
from math import comb, factorial
from fractions import Fraction as Q
from functools import lru_cache
from edge_contacts import CENTERS,W,point,mul,add,scale,div,rounded
from critical100 import X0,Y0

M=6
D=10**85
Z=point(0)
ONE=point(D)
O=(0,0,0)
def rnd(a):
    return int((a[0]*D)//1),int(-((-a[1]*D)//1))
def times(a,b):
    l,h=mul(a,b)
    return l//D,-(-h//D)
def quotient(a,b):return rnd(div(a,b))
def show(label,a):
    for d in (24,18,13,9,5,2,0,-5,-10):
        t=Q(10)**d
        l=a[0]*t//D;h=-(-a[1]*t//D)
        if h-l<=2:
            print(label,l,h,'times 10^',-d)
            return
    raise ValueError(label)

@lru_cache(None)
def stir(n):
    if not n:return (1,)+(0,)*M
    h=stir(n-1)
    return (1,)+tuple(h[i]-(n-1)*h[i-1] for i in range(1,M+1))

def tprod(p,q):
    g={}
    for (x,y,w),a in p.items():
        for (i,j,h),b in q.items():
            if x+y+w+i+j+h<=M:
                t=(x+i,y+j,w+h)
                g[t]=add(g.get(t,Z),times(a,b))
    return g

def lin(*args):
    g={}
    for c,p in args:
        for t,a in p.items():g[t]=add(g.get(t,Z),scale(c,a))
    return g

def equation(k,return_rows=False):
    if k==3:
        X=tuple(int(x*W//1) for x in X0)
        X=(X[0],X[1]+1)
        Y=(int(Y0[0]*W//1),int(Y0[1]*W//1)+1)
        assert X[0]//W==X[1]//W==1
    else:
        x,y=(int(Q(t)*W) for t in CENTERS[k])
        X=x-10**14,x+10**14
        Y=y-1000,y+1000
        assert X[0]//W==X[1]//W==24
    stop=X[0]//W
    @lru_cache(None)
    def power(d,h):
        return (X[0]-d*W)**h,(X[1]-d*W)**h
    wp=[W**i for i in range(2*k+6)]
    yp=[(Y[0]**i,Y[1]**i) for i in range(k+2)]
    f=2*k+4
    def row(i):
        # All coefficients multiplied by f! W^f.
        h={}
        for b in (0,1):
            for g in range(min((i-b)//2,stop)+1):
                m=i-b-2*g
                d=2*i-1-b-2*g
                t=comb(i-b-g,g)*(factorial(f)//factorial(d))
                sums=[]
                for l in range(min(d,M-b)+1):
                    sums.append(add(*(scale((-1)**a*comb(m,a),power(g+a,d-l))
                                      for a in range(min(m,stop-g)+1))))
                for w in range(min(d,M-b)+1):
                    for x in range(min(d-w,M-b-w)+1):
                        c=t*stir(d)[w]*comb(d-w,x)
                        for y in range(min(g,M-b-w-x)+1):
                            val=scale(c*comb(g,y)*wp[f-d+w+x-g+y],
                                      mul(yp[g-y],sums[w+x]))
                            u=(x,y,w+b)
                            h[u]=add(h.get(u,Z),val)
        return h
    def mass(i):
        # All coefficients multiplied by W^(k+2).
        g={}
        for b in range(2 if k==3 else 1):
            for j in range((i-b)//2+1):
                for y in range(min(j,M-b)+1):
                    t=(0,y,b)
                    g[t]=add(g.get(t,Z),scale(comb(i-b-j,j)*comb(j,y)*
                                wp[k+2-j+y],yp[j-y]))
        return g
    def small(a,den):
        return {t:quotient(x,point(den)) for t,x in a.items()}
    B=[row(i) for i in range(k,k+3)]
    q=B[1][O][0]
    r=mass(k+1)[O][0]
    assert q>0 and r>0
    a,b,c=(small(g,q) for g in B)
    y=small(mass(k+1),r)
    y2=tprod(y,y)
    if k==3:
        left=lin((3,tprod(small(mass(3),r),small(mass(5),r))))
        right=lin((4,y2))
    else:
        j=k+1
        z=small({(0,y,0):scale(comb(j,y)*wp[2*(k+2)-j+y],yp[j-y])
                 for y in range(M+1)},r*r)
        C=(k+1)*(k+3)
        left=lin((C-k-2,y2),((k+2)**2,z))
        right=lin((C,y2))
    if return_rows:return a,b,c,left,right
    F=lin((1,tprod(left,tprod(b,b))),(-1,tprod(right,tprod(a,c))))
    for t in (O,(1,0,0)):
        assert F[t][0]<=0<=F[t][1]
        F[t]=Z
    return F

def fdiff(F):
    # (F(x+v,y,v)-F(x,y,v))/v to total degree 5
    H={}
    for (x,y,w),a in F.items():
        for i in range(x):
            t=(i,y,w+x-i-1)
            H[t]=add(H.get(t,Z),scale(comb(x,i),a))
    return H

def composition(f,u,l,m):
    @lru_cache(None)
    def coeff(i,j,h):
        if h<i+j:return Z
        if not i and not j:return ONE if h==0 else Z
        a=u if i else l
        x,y=(i-1,j) if i else (i,j-1)
        return add(*(times(a[n],coeff(x,y,h-n)) for n in range(1,min(len(a),h+1))))
    return add(*(times(c,coeff(i,j,m-w)) for (i,j,w),c in f.items() if i+j+w<=m))

def check(k):
    print("score",k,flush=True)
    F=equation(k)
    H=fdiff(F)
    A=F[0,1,0]
    B=H[1,0,0]
    C=H[0,1,0]
    assert A[1]<0<B[0]
    u=[Z];l=[Z]
    for m in range(1,6):
        g=composition(F,u,l,m)
        h=composition(H,u,l,m)
        b=quotient(scale(-1,g),A)
        a=quotient(scale(-1,add(h,times(C,b))),B)
        u.append(a);l.append(b)
        show('u'+str(m),a)
        show('lambda'+str(m),b)
        for f in F,H:
            s=composition(f,u,l,m)
            assert s[0]<=0<=s[1]
    a,b,c,d=u[2:]
    R=add(times(times(a,a),d),scale(-3,times(times(a,b),c)),scale(2,times(times(b,b),b)))
    show('conic obstruction',R)
    assert a[0]*a[1]>0 and R[0]*R[1]>0
    print('PASS nonzero invariant',flush=True)
    return u,l,R
if __name__=='__main__':
    for k in (3,114,116):check(k)
