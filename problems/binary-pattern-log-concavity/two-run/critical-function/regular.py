"""Smoothing and marked-derivative certificates for 3 <= p <= 31.
All arithmetic is exact. Run with Python 3.10+ and assertions on.
"""
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
from math import comb
from finite import R0, CAP, poly, diff, sign, row, transform

# H: least number of quadratic factors in a regular block.
# M: number of quadratic factors in the one block that can carry marks.
# The modified Euler operator on r cells is E-(a/b)*r.
TABLE = {
    3:(1,16,3,2), 4:(20,20,8,5), 5:(8,8,8,5), 6:(9,12,8,5),
    7:(7,10,3,2), 8:(6,8,7,5), 9:(6,7,4,3), 10:(6,6,13,10),
    11:(5,6,5,4), 12:(5,5,6,5), 13:(4,5,6,5),
    **{p:(4,4,11,10) for p in range(14,18)},
    **{p:(3,3,1,1) for p in range(18,32)}
}
C=1000 # slope constant = 1/C

def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    return c

def scale(a,q):
    return [x*q for x in a]

def euler(a):
    return [i*x for i,x in enumerate(a)]

def atom(p,a):
    U=[0]+[1]*p
    return add(poly(U,U),[0]*p+[a])

@lru_cache(None)
def block(p,m,l):
    """Product of m factors (U^2+d V), l of them with d=140 and the others zero."""
    assert 0<=l<=m
    if m==0:return [1]
    if l:return poly(block(p,m-1,l-1),atom(p,4*CAP))
    return poly(block(p,m-1,0),atom(p,0))

def marked(p,odd):
    U=[0]+[1]*p
    A=U if odd else [1]
    # Two distinguished factors. One of them acquires an extra U.
    out=[poly(A,poly(atom(p,i),add(atom(p,j),U)))
         for i in [0,4*CAP] for j in [0,4*CAP]]
    if odd:out.extend(poly(add(U,[1]),block(p,2,j)) for j in range(3))
    return out

def derivative(p,m,l,a,b):
    """G=(p^2+35/x)U. Check signs after 2m+1 partial sums."""
    r=2*m
    U=[0]+[1]*p
    G=add(scale(U,p*p),scale(U[1:],CAP))
    W=block(p,m,l)
    diffW=add(scale(poly(G,W),a*r),
              add(scale(poly(euler(G),W),b*r),scale(poly(G,euler(W)),-b)))
    for _ in range(r+1):
        diffW=list(accumulate(diffW))
        assert diffW[-1]>=0, ('derivative tail',p,m,l)
    assert min(diffW)>=0,('derivative',p,m,l)

def data(p,r,W):
    """At index t give the coefficients t-1,t,t+1 and [x^t] LY for Y=L^r W."""
    n=r*p+2*r+5
    y=W+[0]*(n+1-len(W))
    for _ in range(r):y=[0]+list(accumulate(y))[:-1]
    c=[0]+list(accumulate(y))
    return list(zip(y[:-2],y[1:-1],y[2:],c[1:-1]))

def paired(y,z,r,p,a,b):
    """Twice the polarized log-concavity and slope determinants."""
    lc=[];sl=[]
    start=p*r+2
    for t,((l,m,h,d),(u,v,w,e)) in enumerate(zip(y,z),1):
        lc.append(2*m*v-l*w-h*u)
        X=t*b-r*a
        sl.append(C*(X*(2*m*v+m*e+v*d)-(X+b)*(h*e+w*d))-b*(h*v+m*w))
    def extend(f):
        return f[:start-1]+diff(f[start-1:start+2*r])
    return extend(lc)+extend(sl)

def tensor(p,m,odd,special,a,b):
    """Bernstein coefficients in independent parameters 0 <= d_i <= 140.
    In every mixed coordinate its two endpoint assignments are symmetrized.
    A single marked block only needs two distinguished factors.
    """
    r=2*m+odd
    base=marked(p,odd) if special else [[1]]
    free=m-2 if special else m
    entries=[[data(p,r,poly(block(p,free,l),q)) for l in range(free+1)] for q in base]
    cases=0
    for i,j in combinations_with_replacement(range(len(base)),2):
        left,right=entries[i],entries[j]
        q={}
        for u in range(free+1):
            for v in range(u,free+1):
                x=paired(left[u],right[v],r,p,a,b)
                if i!=j and u!=v:
                    y=paired(left[v],right[u],r,p,a,b)
                    x=[w+t for w,t in zip(x,y)]
                else:x=scale(x,2)
                q[u,v]=x
        for v in range(free+1):
            wt=[(1+(2*k<v))*comb(v,k) for k in range(v//2+1)]
            for u in range(free+1-v):
                if v<2:
                    lo=min(q[u,u+v])
                else:
                    rows=[q[u+k,u+v-k] for k in range(v//2+1)]
                    lo=min(sum(x*w for x,w in zip(z,wt)) for z in zip(*rows))
                assert lo>=0,('polarization',p,m,odd,special,i,j,u,v)
                cases+=1
    return cases

def single(p,i,e,h,a,b,slope):
    """W_i=H_i+e H_{i-1} as one polynomial in z. h free factors L."""
    start=p*i+2
    # [x^t]L^h W_i=M(i,h-1;t-1),  t=0 is zero.
    Y=[[0]*(i//2+1)]+[row(i,h-1,t-1,p,e) for t in range(1,start+2*h+2)]
    d=Y[0]; lc=[]; sl=[]
    for t in range(1,start+2*h+1):
        l,m,u=Y[t-1:t+2]
        mm=poly(m,m)
        lc.append(add(mm,scale(poly(l,u),-1)))
        if slope:
            X=b*t-i*a
            v=add(scale(poly(m,add(d,m)),C*X),scale(poly(u,d),-C*(X+b)))
            sl.append(add(v,scale(poly(u,m),-b)))
        d=add(d,m)
    for name,T in [('lc',lc),('slope',sl)]:
        if not T:continue
        items=T[:start-1]+transform(T[start-1:])
        for j,x in enumerate(items):
            assert sign(x),('row',name,p,i,e,h,j+1)
    return len(lc)+len(sl)

def regular(p):
    H,M,a,b=TABLE[p]
    R=R0[p] if p<len(R0) else 9
    assert 2*H<=R-2 and 2*M>=4 and 0<b<=a and 5*a<=8*b
    cases=0
    for h in range(H,2*H):
        cases+=tensor(p,h,0,False,a,b)
        for l in range(h+1): derivative(p,h,l,a,b)
    for odd in (0,1):
        cases+=tensor(p,M,odd,True,a,b)
    total=0
    for i in range(2,2*(H+M)):
        for e in (0,1):
            if not e and i>=2*H:continue
            total+=single(p,i,e,max(i,R-1),a,b,i>=R-1)
    print('regular',p,'tensor cases',cases,'direct rows',total,flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    for p in TABLE:regular(p)
