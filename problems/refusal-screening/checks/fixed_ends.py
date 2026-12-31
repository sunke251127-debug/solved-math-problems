"""Finite part of the fixed-end-layer theorem, Section 9 of layers.pdf.

Run with Python 3.10+ without -O. No external files or packages.
Mode + means the ones are contacts. Mode - means the ones are holes.
The arrays a,b list the positive degrees of the ones. X and Y below
store bit masks of the rows and columns of the ones, respectively.
"""
from functools import cache
from itertools import combinations
import sys


@cache
def corner(h,m,n):
    """Ferrers value on a rectangle, with zero-based indices."""
    return sum(max(0,h-2*(i+j+1)) for i in range(m) for j in range(n))


def parts(size,r):
    if size == 0:
        yield ()
        return
    for x in range(min(r,size),0,-1):
        for rest in parts(size-x,x):
            yield (x,)+rest


@cache
def pair(x,y,r):
    return min(r*l+(x-l)*(y-l) for l in range(min(x,y)+1))


@cache
def lower(a,r):
    """Lower bound on r Q, using only the degrees on one side."""
    return r*sum(d*d+d for d in a)+2*sum(pair(x,y,r) for x,y in combinations(a,2))


def profiles(h):
    # If there is a violation, minimize size, then maximize the sum
    # of degree squares. Isolated vertices can be suppressed.
    for r in range(1,h-1):
        for size in range(r,r*(h-r)):
            k=(size+r-1)//r
            cap=h*size-corner(h,k,max(k,r))
            if cap<=2*size:
                continue
            choices=[a for a in parts(size,r) if a.count(1)<=r and lower(a,r)<cap*r]
            for a in choices:
                if a[0]!=r:
                    continue
                for b in choices:
                    # Transpose so that a is lexicographically at least b.
                    if a<b or len(a)<b[0] or len(b)<r:
                        continue
                    goal=h*size-corner(h,len(a),len(b))
                    squares=sum(x*x for x in a+b)
                    if squares>=goal or max(lower(a,r),lower(b,r))>=goal*r:
                        continue
                    # Count the ones of the first j rows by columns.
                    if any(sum(a[:j])>sum(min(d,j) for d in b) for j in range(1,b[0]+1)):
                        continue
                    yield a,b,goal-squares


@cache
def subsets(b,r):
    """Nonincreasing submultisets of size r."""
    if not r:
        return ((),)
    return tuple((b[i],)+s for i in range(len(b)+1-r) if i==0 or b[i-1]!=b[i]
                 for s in subsets(b[i+1:],r-1))


@cache
def extra(mode,rest,cols,s):
    """Minimum r times the remaining deletion surcharge, total overlap s."""
    r=len(cols)
    if not rest:
        return float('inf') if s else 0
    best=float('inf')
    d=rest[0]
    for l in range(min(d,s)+1):
        if d==r and l==r-1:
            continue  # excluded two-row compression
        w=d-l
        if mode=='-':
            forced=max(0,sum(y<=w for y in cols)-l)
        else:
            forced=w if 1 in cols else 0
        term=l*(r-w)+r*forced+extra(mode,rest[1:],cols,s-l)
        best=min(best,term)
    return best


def possible(mode,a,b,h):
    r=a[0]
    rhs=(r*(h-r)-sum(a))*r
    for cols in subsets(b,r):
        if mode=='+' and cols[0]+r>=h:
            continue
        if 1 in cols and cols.count(1)!=b.count(1):
            continue
        if extra(mode,a[1:],cols,sum(cols)-r)<rhs:
            return True
    return False


@cache
def masks(rem,d):
    return tuple(sum(1<<i for i in ix) for ix in
                 combinations([i for i,v in enumerate(rem) if v],d))


def fill(mode,a,b,h,counts):
    r=a[0]
    eq=[(j,j-1) for j in range(1,len(b)) if b[j]==b[j-1]]
    rhs=r*(r*(h-r)-sum(a))
    same=[[k for k in range(i) if a[k]==d] for i,d in enumerate(a)]
    twins=[(j,k) for j in range(len(b)) for k in range(j) if b[j]==b[k]]
    def gen(X,Y,rem):
        i=len(X)
        counts[1]+=1
        if i==len(a):
            assert not any(rem)
            counts[2]+=1
            yield X,Y
            return
        d=a[i]
        for v in masks(rem,d):
            if mode=='+' and b[(v&-v).bit_length()-1]+d>=h:
                continue
            # Choose the lexicographically least tuple of integer row
            # masks under permutations within each degree on either side.
            if same[i] and v<X[-1]:
                continue
            if any((X[k]^v).bit_count()==2 for k in same[i]):
                continue
            if any(Y[j]==Y[k] and v>>j&1 and not v>>k&1 for j,k in eq):
                continue
            left=tuple(u-((v>>j)&1) for j,u in enumerate(rem))
            if max(left)>len(a)-i-1:
                continue
            if d==r:
                cols=tuple(x for j,x in enumerate(b) if v>>j&1)
                if extra(mode,a[1:],cols,sum(cols)-r)>=rhs:
                    continue
            Z=tuple(c+(((v>>j)&1)<<i) for j,c in enumerate(Y))
            if any(not left[j] and not left[k] and (Z[j]^Z[k]).bit_count()==2
                   for j,k in twins):
                continue
            yield from gen(X+(v,),Z,left)
    yield from gen((),(0,)*len(b),b)


def match_sum(mode,X,Y,need):
    """Use exact residual matching numbers, stopping as soon as sufficient."""
    if mode=='-':
        rows=tuple(((1<<len(Y))-1)^x for x in X)
        cols=tuple(((1<<len(X))-1)^y for y in Y)
    else:
        rows,cols=X,Y

    def nu(A,B):
        if not A or not B:
            return 0
        bit=A&-A
        i=bit.bit_length()-1
        A-=bit
        best=nu(A,B)
        free=rows[i]&B
        while free:
            v=free&-free
            best=max(best,1+nu(A,B-v))
            free-=v
        return best

    for i,u in enumerate(rows):
        for j,v in enumerate(cols):
            if u>>j&1:
                need-=nu(((1<<len(rows))-1)^v,((1<<len(cols))-1)^u)
                if need<=0:
                    return
    raise AssertionError((mode,X,Y,need))


def run(mode,h):
    counts=[0,0,0]
    for a,b,need in profiles(h):
        if not possible(mode,a,b,h):
            continue
        if a[0]==b[0] and not possible(mode,b,a,h):
            continue
        counts[0]+=1
        for X,Y in fill(mode,a,b,h,counts):
            assert tuple(map(int.bit_count,X))==a and tuple(map(int.bit_count,Y))==b
            match_sum(mode,X,Y,need)
    masks.cache_clear()
    extra.cache_clear()
    print(mode,h,*counts,flush=True)
    return tuple(counts)


if __name__=='__main__':
    if not __debug__ or sys.version_info<(3,10):
        raise RuntimeError('Use Python 3.10+ without -O')
    print('mode h profiles recursion_nodes final_matrices')
    expected={'+':[(0,0,0),(7,27,3),(346,3175,107),(17807,2542324,19521)],
              '-':[(0,0,0),(5,13,1),(255,2314,73),(10238,1122368,11758)]}
    for sign in ('+','-'):
        assert [run(sign,h) for h in (4,6,8,10)]==expected[sign]
    print('Both fixed-end inequalities passed.')
