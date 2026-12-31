"""Small independent checks of the flag extension. Only the standard library.
The state search uses subspace intersection dimensions and order directly.
"""
from functools import lru_cache
from itertools import product,combinations
from math import comb,lcm
from hit_shadow import vectors,indices
from union_check import antichains,samples,minimal,support

def hist(mask,n):
    return tuple((mask&((1<<i)-1)).bit_count() for i in range(1,n+1))

def patterns(n):
    # All distinct minimal monotone requirements on a full coordinate flag:
    # jumps in dimensions are at most one. Include simultaneous jumps.
    counts=[hist(x,n) for x in range(1<<n)]
    for p in counts:
        for q in counts:
            if all(x+y<=i for i,(x,y) in enumerate(zip(p,q),1)):yield p,q

def dominates(a,p):
    return all(x>=y for x,y in zip(a,p))

def direct(n,binary):
    S,d,T=vectors(n,binary)
    dim=dict(zip(S,d))
    trace=[tuple(dim[v&w] for w in T[1:]) for v in S]
    meets=[sum(1<<j for j,w in enumerate(S) if v&w) for v in S]
    size=[sum(1<<j for j,x in enumerate(d) if x<=h) for h in range(n+1)]
    coord=[(j,I,hist(I,n),hist(((1<<j)-1)^I,n)) for j in range(n+1) for I in range(1<<j)]
    cnt=cases=0
    for p,q in patterns(n):
        den={}
        for j,I,tr,co in coord:
            if dominates(tr,p) and dominates(co,q):
                a=I.bit_count()
                den[a,j-a]=den.get((a,j-a),0)+1
        goodA=[i for i,M in enumerate(trace) if dominates(M,p)]
        goodB=[j for j,M in enumerate(trace) if dominates(M,q)]
        assert (p[-1],n-p[-1]) in den
        scale=lcm(*den.values())
        # For t_i>a+b the extra upper constraints in the paper reduce to
        # b>=q_i. Test only actual pairs, whose dimensions already obey it.
        rule={j:[(d[i],size[d[j]]&meets[i],scale//den[d[i],d[j]]) for i in goodA
                 if i!=j and not (S[i]&S[j])] for j in goodB}
        if 0 in goodA and 0 in goodB:
            rule[0].append((0,0,scale))
        @lru_cache(None)
        def opt(low,mask):
            val=0
            for j in indices(mask):
                for a,m,c in rule[j]:
                    if a>=low:val=max(val,c+opt(a,m&mask))
            return val
        assert opt(0,sum(1<<j for j in goodB))==scale
        cnt+=opt.cache_info().currsize;cases+=1
        opt.cache_clear()
    print('binary spaces' if binary else 'sets',n,'flags',cases,'states',cnt,flush=True)

def lower_ranks():
    # D(h) computed by direct enumeration. Long tails of flag constraints
    # deliberately reach beyond the tested core.
    cases=0
    n=6
    for k in range(1,5):
        for mask in range(1<<n):
            p=hist(mask,n)
            if p[-1]>k:continue
            def rows(h):
                return [f for f in combinations(range(h),k)
                        if dominates(hist(sum(1<<a for a in f),n),p)]
            T={h:len(rows(h)) for h in range(k,k+8)}
            for K in range(1,9):
                H=K+k-1
                obj=max(m*T[K+k-m] for m in range(1,K+1))
                assert obj*2**(k+1)>=K*T[H]
                tr=min(n,H-1)
                if k in p:tr=min(tr,p.index(k)+1)
                assert tr<=T[H]+k-1
                for h in range(k,H):
                    assert T[h]*comb(h+1,k)>=T[h+1]*comb(h,k)
                cases+=1
    print('thresholds with nested lower quotas',cases)

def exhaustive():
    cases=0
    for n in range(1,5):
        trans=tuple(samples(n,n))
        for F in antichains(n):
            k=max(1,max(x.bit_count() for x in F)-1)
            small=[x for x in trans if minimal(F,x)]
            # The strongest prefix requirements simultaneously satisfied
            # by all original edges, clipped to k.
            p=tuple(min(k,*J) for J in zip(*(hist(x,n) for x in F)))
            for K in range(1,n+1):
                H=K+k-1
                cnt={h:sum(dominates(hist(sum(1<<i for i in w),n),p)
                            for w in combinations(range(h),k)) for h in range(k,H+1)}
                L=max(m*cnt[K+k-m] for m in range(1,K+1))
                U=support(x for x in small if x.bit_count()<=K).bit_count()
                assert U<=L+2*k*cnt[H]
                cases+=1
    print('finite families at their strongest prefix quotas',cases)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    for n in range(1,6):direct(n,False)
    for n in range(1,5):direct(n,True)
    lower_ranks()
    exhaustive()
    print('nested-quota checks passed')
