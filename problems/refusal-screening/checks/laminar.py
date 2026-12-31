"""Layered unit set cover with a fixed budget of failed labels.

Usage: python -B laminar.py       (writes only laminar*.csv in 结果).
No solver, network or external library.  A labelled tree is represented
by its tuple of children; () is a private labelled leaf.  A forest is a
tuple of trees.  A unary parent and its child have identical supports.
The bivariate-profile algorithm and the incidence-matrix oracle share
neither a last-round optimizer nor a recurrence for the first decision.
"""
from functools import lru_cache
from itertools import combinations
from math import inf, comb, isqrt
from bisect import bisect_right
from pathlib import Path
from hashlib import sha256
import csv

OUT=Path(__file__).resolve().parent/'结果'
cache=lru_cache(maxsize=None)

def l1(a):
    """(value, number of roots), at most two failures."""
    assert a>=3
    def g(h):
        m,e=divmod(a-h,2)
        return h*(1+m*(m+1+e))+e
    return max((g(h),h) for h in range(1,a-1))

def l2(a):
    assert a>=3
    w,e=divmod(a,3)
    return (w*w+w+1,(w+1)**2,w*w+2*w+3)[e]

def fixed(v):
    if not v:return 0
    h=(2*(v+2)+2)//3
    return h+(v+2-h)*comb(h,2)

def cap_policy(a):
    """(upper bound, first path prefix b, one-failure success budget u).
    Condition on a reserve q. Choose the smallest b and largest u feasible.
    The reserve only needs to change at a value of one of the three bounds.
    """
    assert a>=3
    n=a-2
    many=[fixed(v) for v in range(n+1)]
    levels={n,*many,*((v+2)**2//4 for v in range(n+1))}
    def cost(q):
        b=n-(bisect_right(many,q)-1)
        u=min(n,isqrt(4*q+3)-2)
        j=min(b,n-u)
        return b+j*(2*(n-u)-j+1)//2+q,b,u
    return min(cost(q) for q in levels if q>=n)

def z2cap(a):
    """Upper bound for zero-credit probes, not restricted to trees."""
    return cap_policy(a)[0]

def witness1(a):
    ans,h=l1(a)
    r=a-h
    m,e=divmod(r,2)
    return tuple((((),)*(r-j),)*j for j in [m+e]+[m]*(h-1))

def witness2(a):
    w,e=divmod(a,3)
    if e==2:
        return ((((),)*(w+1),)*w,)*w+((((),)*w,)*(w+1),)
    return ((((),)*w,)*w,)*(w+e)

def incidence(trees):
    # Rows are labels. Column indices stand for demands.
    rows=[]
    col=0
    def visit(t):
        nonlocal col
        start=col
        if t:
            for u in t: visit(u)
        else:
            col+=1
        rows.append((1<<col)-(1<<start))
    for t in trees:visit(t)
    return tuple(rows),col

def submasks(m):
    s=m
    while True:
        yield s
        if not s:break
        s=(s-1)&m

def bits(m):
    while m:
        yield m&-m
        m&=m-1

def by_matrix(rows,n,f,do_seq=True):
    """Direct minimax. Any label may be queried next. Enumerate all first
    sets with potential to improve the incumbent and all rejection subsets
    until refuted. Optimize the final robust multicover by subset search.
    Neither the incidence columns nor the rows need be laminar."""
    all_rows=(1<<len(rows))-1
    all_cols=(1<<n)-1
    mask={1<<i:r for i,r in enumerate(rows)}
    @cache
    def union(s):
        if not s:return 0
        return union(s&(s-1))|mask[s&-s]
    @cache
    def seq(s,t,z):
        if not t:return 0
        if t&~union(s):return inf
        best=inf
        for x in bits(s):
            if not t&mask[x]:continue   # useless. Ignoring it cannot hurt.
            v=seq(s^x,t&~mask[x],z)
            if z and v<best:v=max(v,seq(s^x,t,z-1))
            if v<best:best=v
        return 1+best
    @cache
    def hits(p,q):
        # Bit mask of demands with at least q providers in this subset.
        if q==1:return union(p)
        if p.bit_count()<q:return 0
        x=p&-p
        return hits(p^x,q)|(hits(p^x,q-1)&mask[x])
    @cache
    def last(s,t,q):
        if not t:return 0
        if t&~union(s) or s.bit_count()<q:return inf
        good=inf
        for p in submasks(s):
            if p.bit_count()>=good or p.bit_count()<q:continue
            if t&~hits(p,q)==0:good=p.bit_count()
        return good
    one=last(all_rows,all_cols,f+1)
    two=one
    for p in submasks(all_rows):
        b=p.bit_count()
        if b>=two:continue
        need=0
        for z in range(min(f,b),-1,-1):
            for fail in combinations(bits(p),z):
                left=all_cols&~union(p^sum(fail))
                need=max(need,last(all_rows^p,left,1+f-z))
                if b+need>=two:break
            if b+need>=two:break
        two=min(two,b+need)
    result=(seq(all_rows,all_cols,f) if do_seq else None,one,two)
    for fn in seq,last,union,hits:fn.cache_clear()
    return result

def pack(rows,n,f):
    return f+max(b.bit_count() for b in range(1,1<<n)
                 if sum((b&r).bit_count()>=2 for r in rows)<=f)

def ideal(trees,f):
    """Enumerate the first f levels of a rooted expansion, no programming
    over histories or special degree formula."""
    def go(front,r):
        if r==0:return len(front)
        return max((go(front[:i]+t+front[i+1:],r-1)
                    for i,t in enumerate(front) if t),default=-inf)
    return f+go(trees,f)

class Solver:
    """Two-batch DP with dominance pruning for any fixed f.
    Profile (b, (L(q,z): q>=1,z>=0,q+z<=f+1)) in q,z order.
    Infeasible costs = inf, unavailable histories = -inf.
    """
    def __init__(self,f):
        self.f=f
        self.keys=[(q,z) for q in range(1,f+2) for z in range(f+2-q)]
        self.index={k:i+1 for i,k in enumerate(self.keys)}
        self.base=((0,)+tuple(inf if not z else -inf for q,z in self.keys),)
        self.maxsize=0
        self.memo={}
    def prune(self,profiles):
        keep=[]
        for v in sorted(set(profiles)):
            # sorted order prevents v from strictly dominating an earlier profile.
            if not any(all(a<=b for a,b in zip(u,v)) for u in keep):
                keep.append(v)
        self.maxsize=max(self.maxsize,len(keep))
        return tuple(keep)
    def join(self,u,v):
        def entry(q,z):
            if z>u[0]+v[0]:return -inf
            return max(u[self.index[q,i]]+v[self.index[q,z-i]]
                       for i in range(max(0,z-v[0]),min(z,u[0])+1))
        return (u[0]+v[0],)+tuple(entry(q,z) for q,z in self.keys)
    def forest(self,trees):
        assert trees
        if trees in self.memo:return self.memo[trees]
        t=trees[-1]
        children=self.forest(t) if t else self.base
        ans=self.prune(self.root(v,x) for v in children for x in (0,1))
        if len(trees)>1:
            left=self.forest(trees[:-1])
            ans=self.prune(self.join(u,v) for u in left for v in ans)
        self.memo[trees]=ans
        return ans
    def root(self,v,buy):
        def entry(q,z):
            if buy:return 0 if z==0 else v[self.index[q,z-1]]
            w=v[self.index[max(1,q-1),z]]
            if w<=0:return w
            return 1 if q==1 else 1+w
        return (v[0]+buy,)+tuple(entry(q,z) for q,z in self.keys)
    def solve(self,trees):
        profiles=self.forest(trees)
        def cost(v):
            return v[0]+max(v[self.index[self.f+1-z,z]] for z in range(self.f+1))
        return min(cost(v) for v in profiles),min(v[self.index[self.f+1,0]] for v in profiles if v[0]==0)

@cache
def rooted(d,n):
    if d==1:return ((),) if n==1 else ()
    return forests(d-1,n-1)

@cache
def forests(d,n):
    """Every unlabelled rooted forest with exactly d labels per path,
    canonically sorted by (size, tree); size n. Includes unary chains."""
    if n==0:return ((),)
    def fill(r,lo):
        if not r:
            yield ()
            return
        for m in range(max(d,lo[0]),r+1):
            for t in rooted(d,m):
                if (m,t)>=lo:
                    for after in fill(r-m,(m,t)):yield (t,)+after
    return tuple(fill(n,(d,())))

@cache
def anyforests(n):
    if n==0:return ((),)
    ans=[]
    for s in range(1,n+1):
        for t in anyforests(s-1):
            for fs in anyforests(n-s):
                if not fs or t<=fs[0]:ans.append((t,)+fs)
    return tuple(ans)

def crop(trees,d):
    if d==1:return ((),)*len(trees)
    return tuple(crop(t,d-1) for t in trees)

def depth_checks():
    # No random sampling. This loop includes paths exceeding f+1,
    # dissimilar path lengths and repeated supports.
    for f,nmax in ((1,9),(2,10),(3,10),(4,10)):
        sol=Solver(f)
        count=unequal=0
        for n in range(f+1,nmax+1):
            for t in anyforests(n):
                rows,m=incidence(t)
                multiplicities=[sum(r>>i&1 for r in rows) for i in range(m)]
                if min(multiplicities)<=f:continue
                a,s,d=by_matrix(rows,m,f)
                v,w=sol.solve(t)
                cut=crop(t,f+1)
                cutrows,cutm=incidence(cut)
                a0=ideal(cut,f)
                d0,s0=sol.solve(cut)
                assert a==a0==pack(rows,m,f)==pack(cutrows,cutm,f),(t,a,a0)
                assert (s,d)==(w,v) and s<=s0 and d<=d0,(t,(s,d),(w,v),s0,d0)
                assert d==a if f==1 else True
                if f==2:assert s<=l1(a)[0] and d<=l2(a)
                count+=1
                unequal+=int(min(multiplicities)!=max(multiplicities))
        print(f'f={f}  n<={nmax}: {count} matrix checks, {unequal} with unequal depths; max profiles {sol.maxsize}',flush=True)
        yield (f,nmax,count,unequal,sol.maxsize)

def exhaust2(nmax=22):
    sol=Solver(2)
    count=0
    for n in range(3,nmax+1):
        for t in forests(3,n):
            d,s=sol.solve(t)
            a=ideal(t,2)
            assert s==n and s<=l1(a)[0] and a<=d<=l2(a)
            if n<=13:
                x,m=incidence(t)
                assert by_matrix(x,m,2,False)==(None,n,d)
            count+=1
        yield n,len(forests(3,n)),count,sol.maxsize,int(n<=13)
    print(f'f=2  n<={nmax}: {count} canonical forests, all tested (independent matrix through 13)',flush=True)

def finite(maxa=1200):
    sol=Solver(2)
    for a in range(3,maxa+1):
        s,h1=l1(a)
        d=l2(a)
        best=0
        for h in range(1,a-1):
            R=a-h
            m,e=divmod(R,2)
            U=h+(R+1)**2//4
            if h==1:v=a
            elif h==2:v=min(U,2*R-1) if R>=4 else U
            else:v=min(U,(h+1)*m+2*e+1)
            assert v<=d,(a,h,U,v,d)
            best=max(best,v)
        assert best==d,(a,best,d)
        upper,b,u=cap_policy(a)
        assert s>=d>=a and d<=upper
        n=a-2
        assert fixed(n)==max(h+(a-h)*comb(h,2) for h in range(2,a))
        if a<=75:
            assert upper==min(c+sum(max(n-i-r,0) for i in range(c))+
                max(fixed(n-c),n,(r+2)**2//4) for c in range(n+1) for r in range(n+1))
        checked1=checked2=''
        if a<=24:
            t1,t2=witness1(a),witness2(a)
            checked1=sol.solve(t1)[1]
            checked2=sol.solve(t2)[0]
            assert checked1==s and checked2==d
            assert ideal(t1,2)==ideal(t2,2)==a
            if a<=6:
                r,m=incidence(t2)
                assert by_matrix(r,m,2)[2]==d
        yield (a,h1,s,d,best,upper,b,u,checked1,checked2)
    print(f'a=3..{maxa}: two-batch envelope and explicit winners through 24, max profiles {sol.maxsize}',flush=True)

def save(name,header,data):
    OUT.mkdir(exist_ok=True)
    path=OUT/name
    with open(path,'w',encoding='utf-8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(header.split())
        w.writerows(data)
    print('OK',sha256(path.read_bytes()).hexdigest(),name,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not run with -O.')
    save('laminar_values.csv','a h_for_one one two upper universal_zero_two_upper b u dp_on_one_witness dp_on_two_witness',finite())
    save('laminar_trees.csv','labels forests cumulative max_profiles matrix_too',exhaust2())
    save('laminar_matrix.csv','failures max_labels forests unequal_depths max_profiles',depth_checks())
