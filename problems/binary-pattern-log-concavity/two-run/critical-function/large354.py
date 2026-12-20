"""Unbounded p (p>=180). Newton coefficients on integral cones.
Standard Python 3.10+, no third-party packages.
"""
from itertools import combinations_with_replacement
from math import comb
import range131 as part
CAP=354
def configure():
    part.CAP=CAP
    part.init()
from finite import poly, row, sign, transform, choose
from regular import add, scale, C, derivative

P=180
def charts(order,degree,evaluate,positive):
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

def vertices(m,odd,mark):
    """A monomial (q,d,c) represents c U^q V^d."""
    def base(m,l):
        return [(2*(m-i),i,comb(l,i)*(4*CAP)**i) for i in range(l+1)]
    def mult(q,f):
        return [(a+q,b,c) for a,b,c in f]
    if not mark:return [base(m,l) for l in range(m+1)]
    assert m==2
    out=[mult(odd,base(2,i+j)+mult(1,base(1,i))) for i in range(2) for j in range(2)]
    if odd:out.extend(mult(1,base(2,j))+base(2,j) for j in range(3))
    return out

def group(m,odd,mark):
    r=2*m+odd
    vs=vertices(m,odd,mark)
    keys={(q,d) for f in vs for q,d,c in f}
    def evaluate(p,t):
        def atom(q,d,h,t0):
            return sum((-1)**l*comb(q,l)*choose(t0-1-(l+d)*p,h+q-1)
                       for l in range(q+1))
        W=[]
        for h,t0 in [(r,t-1),(r,t),(r,t+1),(r+1,t)]:
            values={(q,d):atom(q,d,h,t0) for q,d in keys}
            W.append([sum(values[q,d]*c for q,d,c in f) for f in vs])
        X=t
        out=[]
        for (l,b,h,d),(u,v,w,e) in combinations_with_replacement(zip(*W),2):
            out.extend([2*b*v-l*w-h*u,C*(X*(2*b*v+b*e+v*d)-(X+1)*(h*e+w*d))-h*v-b*w])
        return out
    def positive(v):
        if min(v)<0:
            print('failed',m,odd,mark,v.index(min(v)),min(v),flush=True)
            return False
        return True
    total=charts(r,4*r,evaluate,positive)
    print(f'p>={P}',m,odd,mark,'coefficient vectors',total,flush=True)

def small(i,e):
    h=8
    def evaluate(p,t):
        l,b,u=(row(i,h-1,T-1,p,e) for T in (t-1,t,t+1))
        return add(poly(b,b),scale(poly(l,u),-1))
    total=charts(i,2*(h+i),evaluate,sign)
    print(f'p>={P} small',i,e,total,flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    configure()
    assert 4*(P-2)*comb(P,3)>=4*CAP*P*P
    for m,odd,mark in [(2,0,False),(3,0,False),(2,0,True),(2,1,True)]:
        group(m,odd,mark)
    for i in range(2,8):
        for e in (0,1):small(i,e)
