"""Newton coefficients for the low-score and unbounded-length cones.

Each driver supplies the minimum p and the weight cap.  Only the original
p>=32 estimate uses the shifted slope variable t-r.
"""
from contextlib import contextmanager
from itertools import combinations_with_replacement
from math import comb

import finite
from finite import CASES, choose, horner, poly, residual, row, sign, transform
from regular import C, add, derivative, scale


@contextmanager
def weight_cap(cap):
    """The finite module caches its Bernstein basis for one cap at a time."""
    if not __debug__:
        raise SystemExit("use assertions")
    saved = finite.CAP
    finite.CAP = cap
    finite.basis.cache_clear()
    try:
        yield
    finally:
        finite.CAP = saved
        finite.basis.cache_clear()


def charts(P,order,degree,evaluate,positive):
    """t-2=m*p+x; 0<=x<p except on the last chart."""
    count=0
    for m in range(order+1):
        last=m==order
        if not last:
            for x in range(P-1):
                vals=transform([evaluate(p,2+m*p+x) for p in range(P,P+degree+1)])
                for j,v in enumerate(vals):
                    assert positive(v),('strip',order,m,x,j)
                count+=len(vals)
        def point(u,v):
            if last:x,p=u,P+v
            else:x,p=P-1+u,P+u+v
            return evaluate(p,2+m*p+x)
        rows=[transform([point(u,v) for u in range(degree+1-v)]) for v in range(degree+1)]
        for i in range(degree+1):
            for j,y in enumerate(transform([r[i] for r in rows[:degree+1-i]])):
                assert positive(y),('cone',order,m,i,j)
                count+=1
    return count

def vertices(cap,m,odd,mark):
    """A monomial (q,d,c) represents c U^q V^d."""
    def base(m,l):
        return [(2*(m-i),i,comb(l,i)*(4*cap)**i) for i in range(l+1)]
    def mult(q,f):
        return [(a+q,b,c) for a,b,c in f]
    if not mark:return [base(m,l) for l in range(m+1)]
    assert m==2
    out=[mult(odd,base(2,i+j)+mult(1,base(1,i))) for i in range(2) for j in range(2)]
    if odd:out.extend(mult(1,base(2,j))+base(2,j) for j in range(3))
    return out

def group(P,cap,m,odd,mark,shifted):
    r=2*m+odd
    vs=vertices(cap,m,odd,mark)
    keys={(q,d) for f in vs for q,d,c in f}
    def evaluate(p,t):
        def atom(q,d,h,t0):
            return sum((-1)**l*comb(q,l)*choose(t0-1-(l+d)*p,h+q-1)
                       for l in range(q+1))
        W=[]
        for h,t0 in [(r,t-1),(r,t),(r,t+1),(r+1,t)]:
            values={(q,d):atom(q,d,h,t0) for q,d in keys}
            W.append([sum(values[q,d]*c for q,d,c in f) for f in vs])
        X=t-r if shifted else t
        out=[]
        for (l,b,h,d),(u,v,w,e) in combinations_with_replacement(zip(*W),2):
            out.extend([2*b*v-l*w-h*u,C*(X*(2*b*v+b*e+v*d)-(X+1)*(h*e+w*d))-h*v-b*w])
        return out
    def positive(v):
        if min(v)<0:
            print('failed',m,odd,mark,v.index(min(v)),min(v),flush=True)
            return False
        return True
    total=charts(P,r,4*r,evaluate,positive)
    print(f'p>={P}',m,odd,mark,'coefficient vectors',total,flush=True)

def small(P,i,e):
    h=8
    def evaluate(p,t):
        l,b,u=(row(i,h-1,T-1,p,e) for T in (t-1,t,t+1))
        return add(poly(b,b),scale(poly(l,u),-1))
    total=charts(P,i,2*(h+i),evaluate,sign)
    print(f'p>={P} small',i,e,total,flush=True)


def unbounded(P, cap, *, shifted=False):
    with weight_cap(cap):
        if shifted:
            assert (P, cap) == (32, 35)
            for p in range(P, 143):
                for l in range(2):
                    derivative(p, 1, l, 1, 1)
        else:
            assert 4*(P-2)*comb(P, 3) >= 4*cap*P*P
        for m, odd, mark in [(2,0,False), (3,0,False), (2,0,True), (2,1,True)]:
            group(P, cap, m, odd, mark, shifted)
        for i in range(2, 8):
            for e in (0, 1):
                small(P, i, e)


def chart(P,cap,r,s,e,q):
    D=4*r+2*s
    count=0
    last=q==r+1
    def at(p,x):
        n=p*q+x
        a=residual(r,s,n,p,e)
        if n>=r+s-e:
            assert a[0]>0 and horner(a,cap)>0,(p,r,s,e,n)
        return a
    if not last:
        for x in range(P-1):
            for j,a in enumerate(transform([at(P+y,x) for y in range(D+1)])):
                assert sign(a),('strip',r,s,e,q,x,j)
            count+=D+1
    def one(x,y):
        return at(P+y,x) if last else at(P+x+y,P-1+x)
    rows=[transform([one(x,y) for x in range(D+1-y)]) for y in range(D+1)]
    for i in range(D+1):
        for j,a in enumerate(transform([v[i] for v in rows[:D+1-i]])):
            assert sign(a),('cone',r,s,e,q,i,j)
    return (count+comb(D+2,2))*2*r


def low_scores(P, cap):
    with weight_cap(cap):
        counts = [chart(P, cap, r, r-sh+d, e, q)
                  for e, sh, d in CASES for r in range(1+sh, 9) for q in range(r+2)]
        print("Charts", len(counts), sum(counts), flush=True)
