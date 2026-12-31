"""Additional certificates for the fixed-end theorem (no external packages).

For up to five rows, group equal columns and truncate their multiplicities.
For a 6 by 6 square use a second enumeration with no profile pruning.
Hall deficiencies below are computed by subsets, not by the recursion
from fixed_ends.py.
"""
from functools import cache
from itertools import product,combinations,permutations
import sys


def types(n):
    """Represent all allowed families of nonempty, nonfull columns."""
    by=[]
    for k in range(1,n):
        cells=[()]
        for v in range(1,1<<n):
            if v.bit_count()==k:
                cells.extend([b+(v,) for b in cells if all((v^x).bit_count()>2 for x in b)])
        by.append(cells)
    iso=[tuple(sum(1<<p[i] for i in range(n) if m>>i&1) for m in range(1<<n))
         for p in permutations(range(n))]
    seen=set()
    for choice in product(*by):
        z=tuple(sorted(sum(choice,())))
        if z not in seen:
            for c in iso:
                seen.add(tuple(sorted(c[x] for x in z)))
            yield z


def deficit(neighbours,weight):
    """Hall deficiency of a list of row masks with column multiplicities."""
    missing=0
    for mask in range(1,1<<len(neighbours)):
        U=0
        for x,q in enumerate(neighbours):
            if mask>>x&1:
                U|=q
        missing=max(missing,mask.bit_count()-weight[U])
    return missing


def cost(rows,cols,size):
    return sum(sorted(2*(i+j+1) for i in range(rows) for j in range(cols))[:size])


def thin(n):
    T=range(n)
    count=shortfall=tie=0
    for family in types(n):
        R=range(len(family))
        H=[sum(1<<j for j in R if family[j]>>i&1) for i in T]
        dif=[[H[i]&~H[x] for x in T] for i in T]
        for sizes in product(range(1,n),repeat=len(family)):
            w=[sum(sizes[j] for j in R if b>>j&1) for b in range(1<<len(family))]
            if any(w[dif[i][x]]==w[dif[x][i]]==1 for i,x in combinations(T,2)):
                continue
            count+=1
            # Upper bound H_* - sum |d_i-d_x| over incomparable pairs.
            loss=0
            for i in T:
                for j,shape in enumerate(family):
                    if shape>>i&1:
                        B=[dif[x][i] for x in T if not shape>>x&1 and 0<w[dif[x][i]]<n-1]
                        loss+=sizes[j]*deficit(B,w)
            for i,x in combinations(T,2):
                u,v=w[dif[i][x]],w[dif[x][i]]
                if 0<min(u,v)<n-1:
                    loss-=abs(u-v)
            if loss<=0:
                continue
            shortfall+=1
            b=sum(sizes)
            d=[w[m] for m in H]
            if n-1 not in sizes:
                base=sum(y*(y+2*i+1) for i,y in enumerate(sorted(d,reverse=True)))
                assert base-cost(n,b,sum(d))>=loss
            else:
                tie+=1
                # Three lengths remain identical, strictly between 0 and
                # the width, under every enlargement of saturated types.
                def stable(I):
                    return (0<d[I[0]]<b and len({d[i] for i in I})==1 and
                            all(len({(family[j]>>i)&1 for i in I})==1
                                for j in R if sizes[j]==n-1))
                assert loss<=2 and any(stable(I) for I in combinations(T,3))
    print('rows',n,'profiles, shortfalls, ties',count,shortfall,tie,flush=True)
    return count,shortfall,tie


def square():
    n=6
    T=range(n)
    weights=[u.bit_count() for u in range(1<<n)]
    floor=[cost(n,n,d) for d in range(n*n+1)]
    counts=[0,0,0]
    @cache
    def choices(prev,split):
        # Adjacent equal column prefixes must first differ by a 1 in the
        # lower-indexed column. Rows are sorted as integers.
        return [(v,split|(v&~(v>>1))) for v in range(prev,1<<n)
                if ((v>>1)&~v&~split)==0]
    @cache
    def forbidden(v):
        return sum(1<<w for w in range(1<<n)
                   if weights[v]==weights[w] and weights[v^w]==2)

    def verify(H):
        counts[0]+=1
        C=tuple(sum(1<<i for i in T if H[i]>>j&1) for j in T)
        if any(forbidden(x)>>y&1 for x,y in combinations(C,2)):
            return
        counts[1]+=1
        goal=floor[sum(weights[u] for u in H)]-sum(weights[u]**2 for u in H+C)
        if goal<=0:
            return
        counts[2]+=1
        for i in T:
            for j in T:
                if H[i]>>j&1:
                    N=[H[x]&~H[i] for x in T if not C[j]>>x&1]
                    goal-=len(N)-deficit(N,weights)
                    if goal<=0:
                        return
        raise AssertionError((H,goal))

    def gen(prev,split,mask,H):
        if len(H)==n:
            verify(H)
            return
        for v,s in choices(prev,split):
            if not mask>>v&1:
                gen(v,s,mask|forbidden(v),H+(v,))
    gen(0,0,0,())
    print('square before and after column filter, matching tests',*counts,flush=True)
    return tuple(counts)


if __name__=='__main__':
    if not __debug__ or sys.version_info<(3,10):
        raise RuntimeError('Use Python 3.10+ without -O')
    assert [thin(n) for n in (3,4,5)]==[(12,0,0),(479,3,0),(335426,80,11)]
    assert square()[:2]==(380370,62960)
    print('Bounded-side checks passed.')
