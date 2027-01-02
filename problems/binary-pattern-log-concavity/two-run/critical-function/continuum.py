"""Exact tensor Bernstein check of the limiting row inequality, 1 <= r < 36.
Uses only Python's standard library. No floating-point operations.
"""
from math import comb, factorial
from functools import lru_cache
from decimal import Decimal, getcontext, MAX_PREC, MAX_EMAX, MIN_EMIN, Inexact
from time import monotonic

def configure():
    c = getcontext()
    c.prec, c.Emax, c.Emin = MAX_PREC, MAX_EMAX, MIN_EMIN
    c.traps[Inexact] = True

@lru_cache(None)
def choose(n):
    return tuple(comb(n,k) for k in range(n+1))

@lru_cache(1024)
def spline(i, l, a, tail):
    # Numerator times (i+l)!, monomials in u-a. No interval rounding.
    D = i+l
    cc = choose(i)
    if a < 0:
        return (0,)*(D+1)
    aa = [a-h for h in range(min(i,a)+1)]
    cv = [(-1)**h*cc[h] for h in range(len(aa))]
    co = [0]*(D+1)
    for k in range(D,-1,-1):
        co[k] = choose(D)[k]*sum(cv)
        cv = [x*y for x,y in zip(cv,aa)]
    if tail:
        assert all(x==0 for x in co[l+1:])
        return tuple(co[:l+1])
    return tuple(co)

def kernels(i,l,a,tail,top):
    # u = a + x/(1+x), except u = a + x on the last interval.
    # z = (57/50)y/(1+y).  Common denominator within each row.
    m = i//2
    n = l if tail else i+l
    row = [[0]*(n+1) for j in range(m+1)]
    mass = [0]*(m+1)
    for j in range(m+1):
        q = comb(i-j,j)*57**j*50**(m-j)
        g = q*(top//factorial(l+i-2*j))
        c = spline(i-2*j,l,a-j,tail)
        if tail:
            b = [x*g for x in c]
        else:
            b = [0]*(n+1)
            for h,v in enumerate(c):
                if v:
                    for k,x in enumerate(choose(n-h)):
                        b[k+h] += x*v
            b = [x*g for x in b]
        for t,d in enumerate(choose(m-j)):
            mass[j+t] += q*d
            rr = row[j+t]
            for k,x in enumerate(b):
                rr[k] += x*d
    assert all(x>=0 for rr in row for x in rr)
    return row,mass

def certificate(r,s,a,tail=False):
    top=factorial(r+s+2)
    A,B,C = [kernels(r+j,s+j,a,tail,top) for j in (-1,0,1)]
    # One extra zero slot separates the x-polynomials even for a=0.
    dx=2*(s if tail else r+s)
    step=dx+1
    def size(D): return len(str(D))
    bound=(s+1)*max(sum(map(sum,row)) for row,m in (A,B,C))**2*max(sum(m) for row,m in (A,B,C))**2
    w=size(bound)
    def encode(pair):
        row,mass=pair
        def pack(v):
            pad='0'*w*(step-len(v[0]))
            return Decimal(pad.join(''.join(str(x).zfill(w) for x in rr[::-1]) for rr in v[::-1]))
        return pack(row),pack([[x] for x in mass])
    (a0,h),(a1,g),(a2,f)=map(encode,(A,B,C))
    left = s*(h*f)*(a1*a1)
    right = (s+1)*(g*g)*(a0*a2)
    slots = step*(2*r)
    x,y = (str(v).zfill(w*slots) for v in (left,right))
    assert len(x)==len(y)==w*slots
    bad=[]
    for j in range(2*r):
        for i in range(step):
            q=w*(slots-1-i-j*step)
            u,v=x[q:q+w],y[q:q+w]
            if tail and i==dx: assert u==v
            elif u<v or (u==v and j in (0,2*r-1) and i in (0,dx) and (a>0 or i==dx)):
                bad.append((i,j))
    return slots,bad

def run(r):
    configure()
    count=0
    t=monotonic()
    for s in range(max(1,r-1),r+2):
        for a in range(1,r+2):
            n,bad=certificate(r,s,a,a==r+1)
            count+=n
            if bad: print("inspect",r,s,a,len(bad),bad[:8],flush=True)
            assert not bad or (r,s,a) in ((3,2,1),(4,3,1))
        # 0<u<=1 has only the monomial of the no-dimer term.
        n,bad=certificate(r,s,0)
        count+=n
        assert not bad
    print("r",r,"slots",count,"sec",round(monotonic()-t,2),flush=True)
    return count

if __name__=="__main__":
    import argparse
    from concurrent.futures import ProcessPoolExecutor
    parser=argparse.ArgumentParser()
    parser.add_argument('--first',type=int,default=1)
    parser.add_argument('--last',type=int,default=35)
    parser.add_argument('--jobs',type=int,default=2)
    x=parser.parse_args()
    with ProcessPoolExecutor(max_workers=x.jobs) as pool:
        print("PASS slots",sum(pool.map(run,range(x.first,x.last+1))))
