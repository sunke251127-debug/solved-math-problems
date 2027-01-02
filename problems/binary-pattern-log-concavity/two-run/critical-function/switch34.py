"""Type IV length switches, k=2p+1, p=2,3,4."""
from math import comb,factorial as fac
from fractions import Fraction as Q
from finite import row,horner,transform,poly,CRIT,mass,residual
from regular import add,scale
from switch2 import derivative,shift
from range354 import E4,strict
T3=[-17433922005,-34093003032,-28410835860,-13162730688,-3710521062,-654735312,-71698608,-4633524,-147744,-648,16]
Z={2:(CRIT,34),3:(T3,130),4:(E4,353)}

def triple(p,k,n):
    return [row(v,v+1,n,p,0) for v in (k-1,k,k+1)]

def diff(p,k,n):
    a,b,c=triple(p,k,n)
    u,v,w=triple(p,k,n+1)
    return add(poly(poly(a,c),poly(v,v)),scale(poly(poly(u,w),poly(b,b)),-1))

def wt(p,k,n):
    a,b,c=triple(p,k,n)
    return add(poly(derivative(poly(a,c)),b),scale(poly(poly(a,c),derivative(b)),-2))

def coeff(p,k,L):
    d=4*(k+1)
    vec=[diff(p,k,n) for n in range(L,L+d+1)]
    out=[[0]*(2*k) for _ in vec]
    f=[1]
    for i,r in enumerate(transform(vec)):
        for j,z in enumerate(f):
            out[j]=add(out[j],scale(r,z*fac(d)//fac(i)))
        f=poly(f,[-i,1])
    assert not any(out[-1]+out[-2])
    return out[:-2]

def inc(r,q):
    return add(poly(derivative(r),q),scale(poly(derivative(q),r),-1))

def value(p,k,n,z):
    a,b,c=[horner(V,z) for V in triple(p,k,n)]
    return (k+1)*(1-Q(a*c,b*b))

def first_opt(p,k,U,L):
    a=L
    v=horner(diff(p,k,a),U)
    if v>=0:return a
    b=2*a
    while horner(diff(p,k,b),U)<0:b*=2
    while b>a+1:
        m=(a+b)//2
        if horner(diff(p,k,m),U)<0:a=m
        else:b=m
    return b

DATA={
  2:(7915691976192,[4,1],[4,3],[663,154,89,63,49,40],11,913,-4),
  3:(796488739603128000,[9,2],[81,36,2],[3071,780,450,318,246,201,170,148],26,8630,-4),
  4:(68441612670161021491200,[256,48,1],[256,80,5],[8433,2312,1348,954,741,606,513,446,394],53,37192,-5)
}

def root_near(pol,lo,n=210):
    hi=Q(lo+1)
    lo=Q(lo)
    assert horner(pol,lo)<0<horner(pol,hi)
    for j in range(n):
        m=(lo+hi)/2
        if horner(pol,m)<0:lo=m
        else:hi=m
    return (lo+hi)/2

def odd(p,k,z):
    return Q(k+1,k+2)*(1-Q((k+1)*z**k,horner(mass(k,p,0),z)**2))

def test(p):
    k=2*p+1
    T,Z0=Z[p]
    U=Z0+1
    L=p*(k+1)
    s=k+1
    gh,m,n,bounds,h,first,guard=DATA[p]
    co=coeff(p,k,L)
    lead=co[-1]
    assert lead==scale(poly(poly(m,n),T),gh)
    for i,q in enumerate(co[:-1]):
        assert horner(q,U)<0
        d=shift(inc(q,lead),Z0)
        assert min(d)>=0 and d[0]>0
        if i<len(co)-1-len(bounds):assert q[-1]<0
        else:
            a=bounds[i-len(co)+1]
            assert q[-1]>0 and horner(q,a)<0<horner(q,a+1)
    assert all(x>y+1 for x,y in zip(bounds,bounds[1:]))
    top=[q[-1] for q in co]
    assert horner(top,h)<0<horner(top,h+1)
    for j in range(2*k+1,L):
        v=residual(k,s,j,p,0)
        assert min(v)>=0 and v[0]>0
    low=max(L,2*k+3)
    for i,r in enumerate(transform([wt(p,k,j) for j in range(low,low+3*s+1)])):
        a=shift(r,Z0)
        assert min(a)>=0 and (i or a[0]>0)
    assert horner(diff(p,k,first-1),U)<0<horner(diff(p,k,first),U)
    assert value(p,k,first,U)>guard>odd(p,k-2,Z0)
    assert odd(p,k,Z0)<0
    print('p,k,base,degree',p,k,L,len(co)-1,'least active length',L+h+1,'minimum at',U,first)
    print('minimum approximately',float(value(p,k,first,U)))
    print('short rows and',len(co)-1,'ratio conditions passed. Increasing coefficient runs start at',len(co)-1-len(bounds))
    R=transform([residual(k,s,j,p,0) for j in range(L,L+2*s+1)])
    assert not any(R[-1])
    assert strict(R[-3],U)
    # Identify the leading sign polynomials and cross-check the Laurent coefficient numerically.
    assert scale(R[-2],-lead[0])==scale(lead,-R[-2][0])
    assert R[-2][0]>0
    F=poly(mass(k,p,0),mass(k,p,0))
    z=root_near(T,Z0)
    a,b,c=co[-1],co[-2],co[-3]
    C=-horner(b,z)/horner(derivative(a),z)
    D=-(horner(derivative(derivative(a)),z)*C/2+horner(derivative(b),z)+horner(c,z)/C)/horner(derivative(a),z)
    multiplier=Q((k+1)*fac(s)**2,(s+1)*horner(F,z)**2)
    slope=-multiplier*horner(derivative(R[-2]),z)/fac(2*s-1)
    second=multiplier*horner(R[-3],z)/fac(2*s-2)
    assert slope>0 and second>0
    assert abs(C-2*second/slope)<Q(1,10**45)
    print('decimal approximations C,D,length offset,A,B,quadratic,oscillation')
    print(*(float(x) for x in (C,D,D+L+Q(1,2),slope,second,second/C**2,second/C**4)))
    for m in [U,Q(Z0*10+{2:5,3:5,4:4}[p],10),Q(Z0*1000+{2:404,3:461,4:344}[p],1000)]:
        assert horner(T,m)>0
        j=first_opt(p,k,m,L)
        assert horner(diff(p,k,j-1),m)<0<horner(diff(p,k,j),m)
        print('weight',m,'unique minimum length',j)
    for j in [L+h+1,first]:
        pol=diff(p,k,j)
        lo=Z0
        hi=U
        while horner(pol,hi)<0:hi*=2
        step=10**15
        lo*=step;hi*=step
        while lo+1<hi:
            mid=(lo+hi)//2
            if horner(pol,Q(mid,step))<0:lo=mid
            else:hi=mid
        assert horner(T,Q(lo,step))>0
        assert horner(pol,Q(lo,step))<0<=horner(pol,Q(hi,step))
        print('switch',j,'lower numerator',lo,'step 1e-15')

if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    for p in [2,3,4]:test(p)
    print("PASS IV 2,3,4 switches")
