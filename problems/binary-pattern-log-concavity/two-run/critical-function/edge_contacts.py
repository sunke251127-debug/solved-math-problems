"""Local envelope contacts in columns 114 and 116, with proofs by integer interval arithmetic.
All operations in a row jet use the same positive implicit denominator.
"""
from math import comb,factorial,prod
from itertools import product
from fractions import Fraction as Q
from functools import lru_cache

CENTERS = {
 114:("24.2919728550369916650926008808511457114103321839556733406",
      "70.1361523735702882389645759742538669791228510312893915526"),
 116:("24.7157967543680673348941645975162297680737104605418092",
      "70.1362202751156740765596547675481626678427701791163744"),
}
W=10**52
def point(x):return x,x
def mul(x,y):
    if x[0]>=0 and y[0]>=0:return x[0]*y[0],x[1]*y[1]
    if x[1]<=0 and y[1]<=0:return x[1]*y[1],x[0]*y[0]
    if x[1]<=0 and y[0]>=0:return x[0]*y[1],x[1]*y[0]
    if x[0]>=0 and y[1]<=0:return x[1]*y[0],x[0]*y[1]
    a=[i*j for i in x for j in y];return min(a),max(a)
def scale(c,a):
    return (c*a[0],c*a[1]) if c>=0 else (c*a[1],c*a[0])
def div(a,b):
    assert b[0]*b[1]>0
    return mul(a,(Q(1,b[1]),Q(1,b[0])))
def add(*args):
    return sum(a[0] for a in args),sum(a[1] for a in args)
def rounded(a,digits=30):
    m=10**digits
    return Q((m*a[0])//1,m),-Q((-m*a[1])//1,m)
def report(name,q,d=18):
    l,h=rounded(q,d)
    assert h-l<=Q(2,10**d)
    print(name,int(l*10**d),int(h*10**d),"units 1e-%d"%d,flush=True)

ALL=[t for t in product(range(3),repeat=3) if sum(t)<=2]
Z=(0,0,0)
U=(1,0,0)
UU=(2,0,0)
L=(0,1,0)
V=(0,0,1)
def pairs(t):
    for a in ALL:
        if all(x<=y for x,y in zip(a,t)):
            yield a, tuple(y-x for x,y in zip(a,t)),prod(comb(y,x) for x,y in zip(a,t))
def jmul(x,y,dims):
    return {t:add(*(scale(c,mul(x[a],y[b])) for a,b,c in pairs(t))) for t in dims}
def jadd(a,x,b,y,dims):
    return {t:add(scale(a,x[t]),scale(b,y[t])) for t in dims}

def jet(k,xb,yb,dims):
    # U=N/p, Y=z/p^2, v=1/p. The first two boxes are scaled by W.
    # The derivatives are evaluated at v=0.
    M=2*k+4
    F=factorial(M)
    assert xb[0]//W==xb[1]//W==24
    ypow=[point(1)]
    for i in range(k+1):
        ypow.append(mul(ypow[-1],yb))
    @lru_cache(None)
    def upow(i,h):
        return (xb[0]-W*i)**h,(xb[1]-W*i)**h
    wpow=[W**h for h in range(M+1)]
    def row(i):
        result={t:point(0) for t in dims}
        for b in (0,1):
            if all(v<b for x,y,v in dims): continue
            for j in range(25):
                d=2*i-1-b-2*j
                co=comb(i-b-j,j)*(F//factorial(d))
                factors=(1,-d*(d-1)//2,d*(d-1)*(3*d*d-7*d+2)//24)
                for t in dims:
                    x,y,v=t
                    if j<y or v<b:continue
                    h=d-(v-b)
                    c=co*factors[v-b]*factorial(v)*comb(h,x)*factorial(x)*comb(j,y)*factorial(y)
                    h-=x
                    term=point(0)
                    for a in range(25-j):
                        term=add(term,scale((-1)**a*comb(i-b-2*j,a),upow(a+j,h)))
                    result[t]=add(result[t],scale(c*wpow[M-h-j+y],mul(ypow[j-y],term)))
        return result
    def weight(const):
        args={}
        for t in dims:
            x,y,v=t
            a=point(0)
            if x==v==0:
                for j in range(y,len(const)):
                    if const[j]:
                        a=add(a,scale(const[j]*comb(j,y)*factorial(y)*wpow[k+1-j+y],ypow[j-y]))
            args[t]=a
        return args
    # f = ((k+1)(k+3)-(k+2))*A^2*B^2 + (k+2)^2*lambda^(k+1)*B^2
    #     - (k+1)(k+3)*A^2*B_- B_+; A=C_{k+1}; odd reference.
    a=weight([comb(k+1-j,j) for j in range((k+1)//2+1)])
    a2=jmul(a,a,dims)
    z={t:scale(wpow[k+1],v) for t,v in weight([0]*(k+1)+[1]).items()}
    # D_odd < Q_k iff (k+2)^3 lambda^(k+1) > A^2
    assert z[Z][0]*(k+2)**3>a2[Z][1]
    R,S,T=map(row,[k,k+1,k+2])
    c=(k+1)*(k+3)
    first=jadd(c-k-2,a2,(k+2)**2,z,dims)
    return jadd(1,jmul(first,jmul(S,S,dims),dims),-c,jmul(a2,jmul(R,T,dims),dims),dims)

def check(k):
    u,z=(int(Q(x)*W) for x in CENTERS[k])
    X=(u-10**14,u+10**14)
    Y=(z-1000,z+1000)
    l=jet(k,X,Y,ALL)
    assert l[UU][0]>0 and l[L][1]<0
    for h,sgn in zip(X,(-1,1)):
        assert scale(sgn,jet(k,point(h),Y,[Z,U])[U])[0]>0
    w=jet(k,point(u),point(Y[0]),[Z,U])
    assert w[Z][0]*W>max(map(abs,w[U]))*10**14
    assert jet(k,point(u),point(Y[1]),[Z])[Z][1]<0
    A=rounded(div(scale(-1,l[V]),l[L]))
    B=rounded(div(scale(-1,add(l[1,0,1],mul(l[1,1,0],A))),l[UU]))
    C=rounded(div(scale(-1,add(l[0,0,2],scale(2,mul(A,l[0,1,1])),mul(mul(A,A),l[0,2,0]),
                 scale(-1,mul(mul(B,B),l[UU])))),scale(2,l[L])))
    E=rounded(div(scale(-1,l[UU]),scale(2,l[L])))
    print("Column",k)
    report("u",div(X,point(W)),36)
    report("lambda",div(Y,point(W)),47)
    for a,b in zip(("lambda1","u1","lambda2","curvature"),(A,B,C,E)):report(a,b)
    return A,B,C,E

if __name__=="__main__":
    for k in CENTERS:check(k)
