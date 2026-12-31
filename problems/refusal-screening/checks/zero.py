"""One failure, no rejection credit. All costs count actual purchases.
Use python zero.py a p to obtain the worst cost and a binary unit-demand
instance witnessing it. With no arguments run the independent checks.
"""
from math import isqrt
from pathlib import Path
from itertools import combinations
from functools import cache
import sys,csv
OUT=Path(__file__).resolve().parent/'结果'

def formula(a,p):
    if a<2 or p<1:raise ValueError('a >= 2 and p >= 1')
    n=a-1
    lo,hi=1,1+n*n//4
    while lo<hi:
        t=(lo+hi)//2
        if n<=(p-1)*t+isqrt(4*t-1):hi=t
        else:lo=t+1
    return n+lo

def build(a,p):
    """Return probe names, demand supports, parameters. Only successful
    purchases earn credit. Duplicate supports would be harmless."""
    n=a-1
    t=formula(a,p)-n-1
    if t==0: # all but one label must succeed
        labels=[f'g{i+1}' for i in range(a)]
        return labels,list(combinations(labels,2)),{'kind':'pairs'}
    if p==1: # Yoo, Theorem 6
        k=(a+1)//2
        labels=[f'u{i+1}' for i in range(k)]
        edges=[]
        for i in range(k):
            for j in range(a-k):
                y=f'y{i+1}.{j+1}'
                labels.append(y)
                edges.append((labels[i],y))
        return labels,edges,{'kind':'stars','k':k}
    b=n-(p-1)*t
    E=(p-2)*t+1
    d=n-E+1
    w=(b-2)//2
    c=n-E-w
    assert b>=2 and c>=2 and d>t+w
    assert (b-w)*(w+1)-w==1+b*b//4>t
    X=[f'x{i+1}' for i in range(E)]
    Z=[f'z{i+1}' for i in range(d)]
    P=[f'p{i+1}' for i in range(E-1)]
    U=[f'u{i+1}' for i in range(c)]
    Y=[[f'y{i+1}.{j+1}' for j in range(w+1)] for i in range(c)]
    labels=X+Z+P+U+sum(Y,[])
    edges=[(x,z) for x in X for z in Z]
    edges.extend((x,q) for i,x in enumerate(X) for q in P[i:])
    edges.extend((z,u,y) for z in Z for u,row in zip(U,Y) for y in row)
    return labels,edges,dict(kind='gated',t=t,b=b,E=E,d=d,w=w,c=c)

def optimize(labels,edges,p):
    """Exhaustive subset oracle. Makes no use of the proposed formula, a,
    distinguished groups or the identity of an alleged optimal first batch.
    After one failure, the exact residual cover is just a minimum hitting set.
    """
    indices={x:1<<i for i,x in enumerate(labels)}
    L=len(labels)
    full=(1<<L)-1
    supports=tuple(sorted({sum(indices[x] for x in q) for q in edges}))
    assert all(q.bit_count()>=2 for q in supports)
    def bits(mask):
        while mask:
            k=mask&-mask;yield k;mask-=k
    def subs(mask,d):
        for c in combinations(bits(mask),d):
            yield sum(c)
    @cache
    def repair(need):
        if not need:return 0
        q=min(need,key=int.bit_count)
        return 1+min(repair(tuple(s for s in need if not (x&s))) for x in bits(q))
    @cache
    def more(paid,bad):
        return repair(tuple(s&~bad for s in supports if not (s&(paid^bad))))
    @cache
    def last(Q):
        # A previously hit demand costs nothing. Otherwise, two new sources.
        need=[s for s in supports if not s&Q]
        if not need:return 0
        forced=0
        for s in need:
            if s.bit_count()==2:forced|=s
        pool=full&~(Q|forced)
        for d in range(pool.bit_count()+1):
            for R in subs(pool,d):
                if all((s&(forced|R)).bit_count()>=2 for s in need):
                    return d+forced.bit_count()
        raise AssertionError
    @cache
    def solve(Q,rounds):
        if not rounds:return L+1 if more(Q,0) else 0
        if not more(Q,0):return 0
        if rounds==1:return last(Q)
        best=last(Q)
        # A first failure can always avoid a still unmet demand for one move.
        lb=more(Q,0)+1
        if best==lb:return best
        for size in range(1,min((full^Q).bit_count(),best-1)+1):
            if size>=best:break
            for S in subs(full^Q,size):
                fullpaid=Q|S
                wc=0
                for x in bits(S):
                    wc=max(wc,more(fullpaid,x))
                    if size+wc>=best:break
                else:
                    best=min(best,size+max(wc,solve(fullpaid,rounds-1)))
                    if best==lb:return best
        return best
    @cache
    def seq(Q):
        if not more(Q,0):return 0
        best=L+1
        for x in bits(full^Q):
            reject=more(Q|x,x)
            if 1+reject>=best: continue
            best=min(best,1+max(reject,seq(Q|x)))
            if best==more(Q,0)+1:break
        return best
    answer=seq(0),solve(0,p)
    for z in [solve,seq,more,last,repair]:z.cache_clear()
    return answer

def check():
    OUT.mkdir(exist_ok=True)
    rows=[]
    for a in range(2,12):
        for p in range(1,min(7,a)+1):
            name,edge,par=build(a,p)
            if len(name)>16 or (par['kind']=='pairs' and p>3 and a>6):continue
            s,v=optimize(name,edge,p)
            expect=formula(a,p)
            print(a,p,len(name),par['kind'],s,v,expect,flush=True)
            assert (s,v)==(a,expect)
            rows.append((a,p,par['kind'],len(name),len(edge),s,v,expect))
    with (OUT/'zero_search.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['a','p','family','labels','demands','seq','batch','formula']);w.writerows(rows)
    table=[]
    from cover import threshold
    # Minimize the upper bound over an independently chosen final residual.
    for a in range(2,162):
        n=a-1
        for p in range(1,13):
            exact=formula(a,p)
            if p==1:check=(a+1)**2//4
            else:check=n+min(max((n-s+p-2)//(p-1),1+s*s//4) for s in range(n+1))
            assert check==exact and (exact==a)==(p>=a-1)
            if a<=48:assert exact<=threshold(a,p)
            _,_,par=build(a,p) if a<=20 else (None,None,{})
            table.append((a,p,exact,exact-a))
    with (OUT/'zero.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['a','p','cost','surcharge']);w.writerows(table)
    print('checked',len(rows),'subset games and',len(table),'arithmetic cases',flush=True)

if __name__=='__main__':
    if len(sys.argv)==3:
        a,p=map(int,sys.argv[1:])
        names,edges,par=build(a,p)
        print(dict(a=a,p=p,cost=formula(a,p),params=par))
        print('Probes:',*names)
        print('Each line requires a bought success:')
        for q in edges:print(*q)
    else:check()
