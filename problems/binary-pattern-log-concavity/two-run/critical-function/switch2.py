"""Exact adjacent length differences for P=2, k=5 (type IV)."""
from math import comb, factorial as fac
from fractions import Fraction as F
from finite import row, horner, transform, poly, CRIT
from regular import add, scale

def difference(n):
    P,Q,R=[row(k,k+1,n,2,0) for k in (4,5,6)]
    p,q,r=[row(k,k+1,n+1,2,0) for k in (4,5,6)]
    return add(poly(poly(P,R),poly(q,q)),scale(poly(poly(p,r),poly(Q,Q)),-1))

def coefficients():
    samples=[difference(n) for n in range(12,12+25)]
    out=[[0]*10 for _ in samples]
    f=[1]
    for i,r in enumerate(transform(samples)):
        for j,v in enumerate(f):
            out[j]=add(out[j],scale(r,v*fac(24)//fac(i)))
        f=poly(f,[-i,1])
    assert not any(out[24]+out[23])
    return out[:23]

def derivative(p):
    return [x*i for i,x in enumerate(p) if i]

def shift(p,n):
    return [sum(p[j]*comb(j,i)*n**(j-i) for j in range(i,len(p))) for i in range(len(p))]

def value(n,z):
    P,Q,R=(horner(row(k,k+1,n,2,0),z) for k in (4,5,6))
    return 6*(1-F(P*R,Q**2))

def weight_sign(n):
    P,Q,R=[row(k,k+1,n,2,0) for k in (4,5,6)]
    return add(poly(derivative(poly(P,R)),Q),scale(poly(poly(P,R),derivative(Q)),-2))

def min_length(z):
    if horner(CRIT,z)<=0: return ()
    f=lambda n:horner(difference(n),z)
    a,b=12,13
    while f(b)<0:b*=2
    while a+1<b:
        j=(a+b)//2
        if f(j)<0:a=j
        else:b=j
    return (b,b+1) if f(b)==0 else (b,)

def switch_bracket(n,digits=15):
    assert n>=24
    p=difference(n)
    D=10**digits
    lo,hi=34*D,35*D
    while horner(p,F(hi,D))<=0:hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if horner(p,F(mid,D))>0:hi=mid
        else:lo=mid
    assert horner(p,F(lo,D))<=0<horner(p,F(hi,D))
    return lo,hi

def constants(a):
    # Taylor coefficients for X(z) = C/(z-xi) + D + O(z-xi).
    lo=F(3440365248857920037,10**17)
    hi=lo+F(1,10**17)
    for _ in range(80):
        m=(lo+hi)/2
        if horner(CRIT,m)>0:hi=m
        else:lo=m
    z=(lo+hi)/2
    p,q,r=a[22],a[21],a[20]
    C=-horner(q,z)/horner(derivative(p),z)
    D=-(horner(derivative(derivative(p)),z)*C/2+horner(derivative(q),z)+horner(r,z)/C)/horner(derivative(p),z)
    return C,D

def main():
    a=coefficients()
    p=a[-1]
    assert p==scale(poly(poly([4,1],[4,3]),CRIT),7915691976192)
    changes={16:663,17:154,18:89,19:63,20:49,21:40}
    for i,q in enumerate(a[:-1]):
        assert horner(q,35)<0
        w=add(poly(derivative(q),p),scale(poly(derivative(p),q),-1))
        co=shift(w,34)
        assert min(co)>=0 and co[0]>0,('increasing ratio',i)
        if i in changes:
            lo=changes[i]
            assert q[-1]>0 and horner(q,lo)<0<horner(q,lo+1)
        else:
            assert q[-1]<=0
    top=[u[9] for u in a]
    assert horner(top,11)<0<horner(top,12)
    for i,r in enumerate(transform([weight_sign(n) for n in range(13,13+19)])):
        assert min(r)>=0 and (i!=0 or r[0]>0),('activity',i)
    assert min_length(F(35))==(913,)
    assert value(913,35)>-4
    assert F(4,5)*(1-F(4*34**3,(8+4*34)**2))<-5
    print('degree, 22 ratio signs, 6 ordered changes, and weight monotonicity verified')
    print('G(913,35) =',value(913,35))
    for n in (24,25,30,50,100,913,5537,10000):
        print('switch',n,switch_bracket(n),'units of 1e-15')
    C,D=constants(a)
    print('C and D (decimal approximations)',float(C),float(D))
    for z in [F(35),F(69,2),F(3441,100),F(34404,1000),F(34403653,10**6)]:
        print(z,min_length(z))
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
