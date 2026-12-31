"""Independent extremal search for the weighted two-families inequality.
A state stores just the remaining B spaces and the last dimension pair.
No exterior bases, shifting, or projection lemma are assumed in this search.
"""
from functools import lru_cache
from math import comb, lcm
from fractions import Fraction as Q

def vectors(n,binary):
    if not binary:
        return list(range(1<<n)), [x.bit_count() for x in range(1<<n)], [(1<<i)-1 for i in range(n+1)]
    # Represent all subspaces of GF(2)^n by masks of their NONZERO elements.
    spaces={0}
    for v in range(1,1<<n):
        for w in list(spaces):
            if (w>>v)&1: continue
            spaces.add(w|sum(1<<(x^v) for x in range(1<<n) if x==0 or (w>>x)&1))
    S=sorted(spaces)
    assert all((w.bit_count()+1)&w.bit_count()==0 for w in S)
    return S, [w.bit_count().bit_length() for w in S], [(1<<(1<<i))-2 for i in range(n+1)]

def denom(a,b,t,p,q):
    n=a+b
    return sum(comb(min(n,t),j)*comb(max(0,n-t),a-j)
               for j in range(p,min(a,t-q)+1))

def indices(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s-=v

def exact(n,binary):
    S,d,T=vectors(n,binary)
    dim=dict(zip(S,d))
    cross=[sum(1<<j for j,y in enumerate(S) if (x&y)!=0) for x in S]
    upto=[sum(1<<j for j,b in enumerate(d) if b<=h) for h in range(n+1)]
    cases=total=0
    for t in range(n+1):
        ix=[dim[x&T[t]] for x in S]
        # Ordered intersection lower bounds, no exact-type assumption.
        for p in range(t+1):
            for q in range(t+1-p):
                den={(a,b):denom(a,b,t,p,q) for a in range(p,n+1) for b in range(q,n-a+1)}
                Z=lcm(*den.values())
                future=sum(1<<j for j,e in enumerate(ix) if e>=q)
                opts=[[(d[i],cross[i]&upto[d[j]], Z//den[d[i],d[j]])
                       for i,A in enumerate(S) if not (A&B) and ix[i]>=p and ix[j]>=q]
                      for j,B in enumerate(S)]
                @lru_cache(None)
                def best(a0,L):
                    result=0
                    for j in indices(L):
                        for a,mask,w in opts[j]:
                            if a>=a0:
                                # B_j itself is always removed by its disjoint A_j.
                                result=max(result,w+best(a,L&mask))
                    return result
                assert best(p,future)==Z, (n,binary,t,p,q)
                total+=best.cache_info().currsize
                best.cache_clear()
                cases+=1
    print(('GF2' if binary else 'sets'), n, 'objects',len(S),'restrictions',cases,'DP states',total,flush=True)
    return total

def layers():
    # At all adjacent nonempty levels test both CDF inequalities exactly.
    c=0
    for u in range(17):
        for t in range(u+4):
            for p in range(t+1):
                for q in range(t+1-p):
                    old=None
                    for a in range(u+1):
                        w=[comb(min(t,u),j)*comb(max(0,u-t),a-j) if p<=j<=t-q and j<=a else 0
                           for j in range(t+1)]
                        if not sum(w):
                            old=None
                            continue
                        if old:
                            x=y=0
                            for s,r in zip(old,w):
                                x0=x
                                x+=s;y+=r
                                assert x0*sum(w)<=y*sum(old)<=x*sum(w)
                            c+=1
                        old=w
    print('nonempty adjacent layer pairs, both stochastic inequalities',c)

def main():
    if not __debug__:raise RuntimeError('assertions required')
    m=5
    s=sum(exact(n,False) for n in range(1,m+1))
    s+=sum(exact(n,True) for n in range(1,5))
    print('total DP states',s)
    layers()
    # Without the dimension order even the unrestricted conclusion can fail.
    pairs=[(3,4),(1,2),(4,1)]
    assert all(not a&b for a,b in pairs) and all(pairs[i][0]&pairs[j][1] for i in range(3) for j in range(i+1,3))
    assert sum(Q(1,comb((a|b).bit_count(),a.bit_count())) for a,b in pairs)==Q(4,3)
    print('unsorted counterexample',pairs,'sum 4/3')
    print('weighted-pairs audit passed')
if __name__=='__main__':main()
