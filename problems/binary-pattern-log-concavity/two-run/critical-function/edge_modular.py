"""Finite-field checks for the field separation of the limiting 114 contact.
Polynomials are in ascending order. No libraries other than the standard library.
"""
from math import comb,factorial
K=114
P=509
def tr(a):
    while a and not a[-1]:a.pop()
    return a
def ev(a,x):
    v=0
    for t in reversed(a):v=(v*x+t)%P
    return v
def derivative(a):
    return tr([i*x%P for i,x in enumerate(a)][1:])
def prod(a,b):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return tr([x%P for x in c])
def lin(r,a,t,b):
    n=max(len(a),len(b))
    return tr([(r*x+t*y)%P for x,y in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b)))])
def rem(a,b):
    a=a[:]
    c=pow(b[-1],-1,P)
    while len(a)>=len(b):
        d=c*a[-1]%P
        j=len(a)-len(b)
        for i,x in enumerate(b):
            a[i+j]=(a[i+j]-d*x)%P
        tr(a)
    return a
def gcd(*polys):
    a=polys[0]
    for b in polys[1:]:
        while b:a,b=b,rem(a,b)
    return [(v*pow(a[-1],-1,P))%P for v in a]
def row(i, length=24):
    f=[]
    for j in range(length+1):
        d=2*i-1-2*j
        c=comb(i-j,j)*pow(factorial(d),-1,P)%P
        a=[0]*(d+1)
        for h in range(length+1-j):
            b=c*(-1)**h*comb(i-2*j,h)%P
            for k in range(d,-1,-1):
                a[k]=(a[k]+b)%P
                b=(-b*(j+h))%P
        f.append([x*comb(d,k)%P for k,x in enumerate(a)])
    return f
def setup(length=24):
    global rows,A,R,S
    rows=[row(i,length) for i in (K,K+1,K+2)]
    j=K+1-K%2
    A=[comb(j-i,i)%P for i in range(j//2+1)]
    c=(K+1)*(j+2)
    S=lin(c,prod(A,A),0,[])
    R=lin(c-j-1,prod(A,A),(j+1)**2,[0]*j+[1])
def res(x,y,z):
    return lin(1,prod(R,prod(y,y)),-1,prod(S,prod(x,z)))
def grad(x,y,z,a,b,c):
    return lin(2,prod(R,prod(y,b)),-1,prod(S,lin(1,prod(a,z),1,prod(x,c))))
def good(g,x,y,z,b):
    return not rem(A,g) and not rem(y,g) and all(len(gcd(g,t))==1 for t in [R,x,z,b])
def horizontal():
    bad=[]
    for u in range(P):
        x,y,z=[tr([ev(f,u) for f in t]) for t in rows]
        a,b,c=[tr([ev(derivative(f),u) for f in t]) for t in rows]
        g=gcd(res(x,y,z),grad(x,y,z,a,b,c))
        if len(g)==1:continue
        if len(g)>1 and good(g,x,y,z,b):continue
        bad.append((u,len(g)-1))
    return bad
def vertical():
    bad=[]
    grid=[list(zip(*(a+[0]*(len(t[0])-len(a)) for a in t))) for t in rows]
    for w in range(P):
        x,y,z=[tr([ev(f,w) for f in t]) for t in grid]
        F=lin(ev(R,w),prod(y,y),-ev(S,w),prod(x,z))
        if not ev(A,w):
            if ev(R,w) and all(len(gcd(y,t))==1 for t in [x,z,derivative(y)]):continue
        g=gcd(F,derivative(F))
        if len(g)!=1:bad.append((w,len(g)-1))
    return bad
def special():
    x,y,z=[[f[-1] for f in t] for t in rows]
    a,b,c=[[f[-2] for f in t] for t in rows]
    A0=gcd(res(x[:1],y[:1],z[:1]),grad(x[:1],y[:1],z[:1],a[:1],b[:1],c[:1]))
    return [len(A0)-1]+[len(gcd(y,t))-1 for t in [x,z,derivative(y)]]+[0 if all(f[0]*f[-1] for f in (x,y,z)) else 1]+[0 if ev(t[-2],len(t)-1)*t[-1][-1] else 1 for t in rows]

def field():
    import critical100 as t
    from contextlib import redirect_stdout
    import io
    with redirect_stdout(io.StringIO()):
        f=t.local()
        p,q=[t.full(f,i) for i in range(2)]
    assert p[-1]%P and q[-1]%P
    def at(x,F):
        assert all(d==0 for a,b,d in F)
        c=[0]*(1+max(b for a,b,d in F))
        for (a,b,d),v in F.items():
            c[b]=(c[b]+v*pow(x,a,P))%P
        assert c[-1]
        return c
    pairs=[]
    for x in range(P):
        if ev(p,x):continue
        assert ev(derivative(p),x)
        a,b=at(x,f),at(x,t.diff(f,0))
        g=gcd(a,b)
        assert len(g)==2 and g[1]==1
        y=(-g[0])%P
        assert ev(q,y)==0 and ev(derivative(q),y)
        pairs.append((x,y))
    assert len(pairs)==4
    (x,y),(z,w),(l,h)=pairs[:3]
    assert ((z-x)*(h-y)-(w-y)*(l-x))%P
    print("column 3, distinct residues (length, activity)",pairs,flush=True)
if __name__=="__main__":
    assert P==509 and all(P%j for j in range(2,23))
    setup()
    assert all(len(g)==25 and all(a[-1] for a in g) for g in rows)
    assert len(A)==58 and len(R)==116 and len(S)==115 and K==114
    assert special()==[0]*8
    print("PASS projective checks",P,flush=True)
    field()
    assert not horizontal()
    print("PASS all",P,"finite length residues",flush=True)
    assert not vertical()
    print("PASS all",P,"finite activity residues")
