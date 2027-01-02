"""The two exceptional cells, exact isolating box & first correction terms.
Python standard library only. Internal coordinates (u, lambda, v=1/p).
"""
from math import comb, factorial, gcd
from fractions import Fraction as Q
from collections import defaultdict
from functools import reduce
from itertools import product
C={(0,0,0):1}
U={(1,0,0):1}
Z={(0,1,0):1}
V={(0,0,1):1}

def add(*args):
    out=defaultdict(int)
    for f in args:
        for a,c in f.items(): out[a]+=c
    return {a:b for a,b in sorted(out.items()) if b}

def mul(f,g):
    h=defaultdict(int)
    for (a,b,c),i in f.items():
        for (u,v,w),j in g.items():
            h[a+u,b+v,c+w]+=i*j
    return dict(h)

def prod(*args):
    return reduce(mul,[{(0,0,0):i} if isinstance(i,int) else i for i in args],C)

def primary(r,unit=False):
    # Type I, 1<=u<=2, v small, lambda=z/p^2.
    D=factorial(2*r+1)
    def mass(i):
        return add(*[prod(comb(i-b-j,j),*([Z]*j),*([V]*b))
                     for b in (0,1) for j in range((i-b)//2+1)])
    def f(i):
        out={}
        for b in (0,1):
            for j in (0,1):
                if 2*j+b>i:continue
                n=2*i-1-b-2*j
                for h in range(min(1-j,i-b-2*j)+1):
                    coeff=comb(i-b-j,j)*(-1)**h*comb(i-b-2*j,h)*(D//factorial(n))
                    q=prod(coeff,*([V]*b),*([Z]*j))
                    for k in range(n):
                        q=mul(q,add(U,prod(-j-h,C),prod(-k,V)))
                    out=add(out,q)
        return out
    a,b,c=[f(i) for i in range(r-1,r+2)]
    A,B,H=([C,C,C] if unit else [mass(i) for i in range(r-1,r+2)])
    return add(prod(r-1,A,H,b,b),prod(-r,B,B,a,c))

def atzero(f):
    return {a:b for a,b in f.items() if a[2]==0}

def primitive(f):
    d=gcd(*f.values())
    return {a:b//d for a,b in f.items()}

def diff(f,i):
    out={}
    for a,b in f.items():
        if a[i]:
            k=list(a)
            k[i]-=1
            out[tuple(k)]=a[i]*b
    return out

def value(f,x,y):
    return sum(c*x**i*y**j for (i,j,k),c in f.items() if not k)

def iprod(x,y):
    v=[i*j for i in x for j in y]
    return min(v),max(v)
def iadd(*args):
    return (sum(i[0] for i in args),sum(i[1] for i in args))
def times(c,x):return iprod((Q(c),Q(c)),x)
def div(x,y):
    assert y[0]*y[1]>0
    return iprod(x,(Q(1,y[1]),Q(1,y[0])))
def bounds(f,X,Y):
    # interval arithmetic here is only used inside a tiny positive box
    assert X[0]>0 and Y[0]>0
    return iadd(*[times(c,(X[0]**i*Y[0]**j,X[1]**i*Y[1]**j)) for (i,j,k),c in f.items() if not k])
def print_bounds(key,X,d=16):
    lo=int(X[0]*10**d//1)
    hi=-int((-X[1]*10**d)//1)
    assert hi-lo<=2
    print(key,lo,hi,"units 1e-%d"%d)

def tensor(f,X,Y,sign=1,depth=0):
    # Strict positivity of sign*f on X times Y by exact Bernstein coefficients.
    d=max(i for i,j,k in f)
    e=max(j for i,j,k in f)
    def table(L,n):
        p,q=L
        common=p.denominator*q.denominator
        a,b=int(common*p),int(common*q)
        return [[common**(n-i)*sum(comb(i,h)*a**(i-h)*b**h*comb(n-i,j-h)
                 for h in range(max(0,j+i-n),min(i,j)+1)) for j in range(n+1)]
                 for i in range(n+1)]
    A,B=table(X,d),table(Y,e)
    ok=all(sum(a*A[i][m]*B[j][n] for (i,j,k),a in f.items())*sign>0
           for m in range(d+1) for n in range(e+1))
    if ok:return 1
    if depth>=18: raise AssertionError((X,Y,sign))
    if X[1]-X[0]>=Y[1]-Y[0]:
        p=sum(X)/2
        return sum(tensor(f,T,Y,sign,depth+1) for T in [(X[0],p),(p,X[1])])
    p=sum(Y)/2
    return sum(tensor(f,X,T,sign,depth+1) for T in [(Y[0],p),(p,Y[1])])

SCALE=10**70
x0=Q(13675712086084187769271191960706375959226047231251222987938640342177379,SCALE)
z0=Q(11394527457350518231729535627122058230833607108468283697379437785411058,SCALE)
X0=(x0-Q(100,SCALE),x0+Q(100,SCALE))
Y0=(z0,z0+Q(1,SCALE))

def local():
    F=primary(4)
    f=primitive(atzero(F))
    g=diff(f,0)
    a,b=Q(134,100),Q(14,10)
    y,z=Q(113,100),Q(114,100)
    pieces=[tensor(primitive(atzero(primary(3))),(Q(1),Q(2)),(Q(0),z))]
    for x1,x2,v1,v2 in [(1,2,0,y),(1,a,y,z),(b,2,y,z)]:
        pieces.append(tensor(f,(Q(x1),Q(x2)),(Q(v1),Q(v2))))
    X,Y=(a,b),(y,z)
    pieces.extend([tensor(diff(f,1),X,Y,-1),tensor(diff(g,0),X,Y),
                   tensor(g,(a,a),Y,-1),tensor(g,(b,b),Y)])
    pieces.append(tensor(primitive(atzero(primary(4,unit=True))),X,Y))
    assert value(f,x0,z)<0
    # Corner signs for the critical point. Convexity and f_z < 0 do the rest.
    for z1 in Y0:
        assert value(g,X0[0],z1)<0<value(g,X0[1],z1)
    assert bounds(diff(g,1),X0,Y0)[0]*bounds(diff(g,1),X0,Y0)[1]>0
    assert value(f,x0,z0)-abs(value(g,x0,z0))*Q(100,SCALE)>0
    assert value(f,x0,Y0[1])<0
    print("positive tensor pieces",pieces)
    print_bounds("u",X0,60)
    print_bounds("lambda",Y0,60)
    def deriv(*v):return bounds(reduce(diff,v,F),X0,Y0)
    a1=div(times(-1,deriv(2)),deriv(1))
    u1=div(times(-1,iadd(deriv(0,2),iprod(deriv(0,1),a1))),deriv(0,0))
    curv=div(times(Q(-1,2),deriv(0,0)),deriv(1))
    a2=div(times(Q(-1,2),iadd(deriv(2,2),times(2,iprod(a1,deriv(1,2))),
                         iprod(iprod(a1,a1),deriv(1,1)),
                         times(-1,iprod(deriv(0,0),iprod(u1,u1))))),deriv(1))
    for s,r in zip(["lambda1","u1","lambda2","curvature"],[a1,u1,a2,curv]):
        print_bounds(s,r,25)
    return f

# Univariate polynomials are stored in ascending order.
def trim(a):
    while a and a[-1]==0:a.pop()
    return a

def det(a):
    # Bareiss elimination, with row pivoting
    sign=1
    prev=1
    n=len(a)
    for j in range(n-1):
        if not a[j][j]:
            for k in range(j+1,n):
                if a[k][j]:
                    a[k],a[j]=a[j],a[k]
                    sign=-sign
                    break
            else:return 0
        c=a[j][j]
        for k in range(j+1,n):
            t=a[k][j]
            for h in range(j+1,n):
                x,r=divmod(a[k][h]*c-t*a[j][h],prev)
                assert not r
                a[k][h]=x
        prev=c
    return sign*a[-1][-1]

def eliminant(f,key):
    # retained variable key=0 for u, 1 for lambda
    g=diff(f,0)
    def degrees(f):
        return max(a[key] for a in f),max(a[1-key] for a in f)
    m,n=degrees(f)
    p,q=degrees(g)
    def sample(v):
        def values(f,d):
            c=[0]*(d+1)
            for a,b in f.items():c[d-a[1-key]]+=b*v**a[key]
            return c
        x,y=values(f,n),values(g,q)
        return det([[0]*i+x+[0]*(q-i-1) for i in range(q)]+
                   [[0]*i+y+[0]*(n-i-1) for i in range(n)])
    D=m*q+n*p
    a=list(map(sample,range(D+1)))
    out=[0]*(D+1)
    w=[1]
    for j in range(D+1):
        x,r=divmod(a[0],factorial(j)); assert not r
        for k,b in enumerate(w):out[k]+=x*b
        w=[a-j*b for a,b in zip([0]+w,w+[0])]
        a=[b-c for c,b in zip(a,a[1:])]
    out=trim(out)
    assert len(out)>1
    return out

def remove(a,b):
    q=[]
    while len(a)>=len(b):
        x,r=divmod(a[-1],b[-1]);assert not r
        q.append(x)
        for i,c in enumerate(reversed(b)):a[-1-i]-=x*c
        assert a.pop()==0
    assert not trim(a)
    return q[::-1]

def full(f,key):
    ex=[([1,-1],22),
        ([9,-168,2422,-21798,127624,-519484,1508962,-3157150,4779096,
          -5230288,4098416,-2243584,815668,-177128,17404],2)] if key==0 else [
        ([4,-15,-5],1),([14,15,5],1),([1,3,1],14),([7,-12,-22,-12,-2],2)]
    a=eliminant(f,key)
    print("resultant degree",len(a)-1,"leading",a[-1])
    for q,m in ex:
        w=(Q(0),Q(0))
        for c in q:w=iadd(iprod(w,(X0,Y0)[key]),(Q(c),Q(c)))
        assert w[0]*w[1]>0
        for _ in range(m):a=remove(a,q[::-1])
    assert len(a)==101
    d=gcd(*a)*(1 if a[-1]>0 else -1)
    return [v//d for v in a]

def monic(a,p):
    if not a:return []
    x=pow(a[-1],-1,p)
    return [y*x%p for y in a]

def rem(a,b,p,quot=False):
    assert b[-1]==1
    n=len(b)
    a=a[:]
    q=[]
    while len(a)>=n:
        x=a.pop()%p
        q.append(x)
        if x:
            d=len(a)-n+1
            for i in range(n-1):a[i+d]-=x*b[i]
    r=trim([x%p for x in a])
    if quot:
        assert not r
        return q[::-1]
    return r

def gcdpoly(a,b,p):
    while b:
        b=monic(b,p)
        a,b=b,rem(a,b,p)
    return monic(a,p)

def degrees_mod(f,p):
    if f[-1]%p==0:return None
    a=monic(f,p)
    if len(gcdpoly(a,trim([j*c%p for j,c in enumerate(a)][1:]),p))!=1:return None
    def mulmod(x,y):
        if not x or not y:return []
        # Kronecker with slots larger than degree*(p-1)^2.
        assert 101*(p-1)**2<2**32
        def enc(z):return int.from_bytes(b''.join(t.to_bytes(4,'little') for t in z),'little')
        r=enc(x)*enc(y)
        z=r.to_bytes(4*(len(x)+len(y)-1),'little')
        return rem([int.from_bytes(z[i:i+4],'little')%p for i in range(0,len(z),4)],a,p)
    def frob(x):
        ans=[1]
        for b in bin(p)[2:]:
            ans=mulmod(ans,ans)
            if b=='1':ans=mulmod(ans,x)
        return ans
    x=[0,1]
    d=1;parts=[]
    while 2*d<=len(a)-1:
        x=frob(x)
        b=x+[0,0]
        b[1]=(b[1]-1)%p
        b=gcdpoly(a,trim(b),p)
        if len(b)>1:
            assert (len(b)-1)%d==0
            parts.extend([d]*((len(b)-1)//d))
            a=rem(a,b,p,True)
            x=rem(x,a,p)
        d+=1
    if len(a)>1:parts.append(len(a)-1)
    assert sum(parts)==100
    return parts

def algebra(f):
    a,b=[full(f,key) for key in range(2)]
    print("primitive leading coefficients",a[-1],b[-1])
    possible=set(range(101))
    for p,expected in ((31,[2,11,87]),(41,[1,5,41,53])):
        q=degrees_mod(a,p)
        assert q==expected==degrees_mod(b,p)
        choices={0}
        for d in q:choices|={j+d for j in choices}
        possible&=choices
        print(p,q,"remaining degree options",len(possible))
    assert possible=={0,100}
    print("PASS irreducibility and cycle types")
    return a,b

if __name__=="__main__":
    f=local()
    a,b=algebra(f)
