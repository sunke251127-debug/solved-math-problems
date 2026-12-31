"""Linear one-list DAG certificate at r=2. Includes the nominal objective.
The selected list is checked independently against every refusal world.
"""
from functools import cache
from itertools import combinations
from random import Random
from instances import offline
from oracle import build
from two import exact
from pathlib import Path
import json

def pack(g,T):
    s=len(g)-1
    @cache
    def best(v,x):
        value,path=0,()
        for i,w in g[v].items():
            if i==x:continue
            rest,p=best(i,x)
            if w+rest>value:value,path=w+rest,(i,)+p
        return value,path
    def truncate(path):
        val=0;prev=s
        for j,v in enumerate(path):
            val+=g[prev][v]
            if val>=T:return path[:j+1]
            prev=v
        raise AssertionError
    L,main=best(s,-1)
    P=(s,)+main
    h=len(truncate(main))
    idx={v:i for i,v in enumerate(P)}
    def make(x):
        val,route=best(s,x)
        assert val>=T
        V=(s,)+route
        last=max(a for a,u in enumerate(V) if u in idx and idx[u]<idx[x])
        nxt=next((a for a in range(last+1,len(V)) if V[a] in idx),len(V))
        lo=idx[V[last]]
        hi=idx[V[nxt]] if nxt<len(V) else len(P)
        assert lo<idx[x]<hi
        alt=P[1:lo+1]+V[last+1:nxt]+P[hi:]
        assert x not in alt
        return (lo+1,min(hi-1,h),truncate(alt))
    candidates=[make(x) for x in P[1:h+1]]
    kept=[];cursor=1
    while cursor<=h:
        a=max((p for p in candidates if p[0]<=cursor<=p[1]),key=lambda p:p[1])
        kept.append(a);cursor=a[1]+1
    for u,v in zip(kept,kept[2:]):assert v[0]>=u[1]+2
    plans=[truncate(main)]+[a[2] for a in kept]
    assert not set.intersection(*(set(p) for p in plans))
    Q=set().union(*(p[1:] for p in plans))
    assert len(Q)<=3*(T-1)
    return Q

def run():
    out=Path(__file__).resolve().parent/'结果';out.mkdir(exist_ok=True)
    stats={}
    rng=Random(713571)
    def test(g,key):
        a=stats.setdefault(key,dict(graphs=0,viable=0,targets=0,exact=0,positive=0,max_ratio=0))
        a['graphs']+=1
        L,r=offline(g,2)
        if r:a['viable']+=1
        for T in range(1,r+1):
            Q=pack(g,T)
            _,fixed,clear,*_=build(g,2,T,L)
            assert fixed(Q)
            clear()
            a['targets']+=1
            if T>1 and len(g)<=11:
                A,B,C=exact(g,T)
                assert B<=A*(T-1) and B<=len(Q)
                a['exact']+=1
                if A:
                    a['positive']+=1
                    a['max_ratio']=max(a['max_ratio'],B/A)
    for n in (3,4,5):
        pairs=list(combinations(range(n),2))
        for m in range(2**len(pairs)):
            g=[{} for _ in range(n)]+[dict.fromkeys(range(n),1)]
            for j,(a,b) in enumerate(pairs):
                if m>>j&1:g[a][b]=1
            test(g,'unit')
    for n in (6,7,8,9,10,13,18):
        for h in range(200):
            g=[{} for _ in range(n+1)]
            for i,j in combinations(range(n),2):
                if rng.random()<.31:g[i][j]=rng.randint(1,7)
            for i in range(n):
                if rng.random()<.65:g[n][i]=rng.randint(1,4)
            test(g,'weighted')
    print(stats)
    (out/'detours.json').write_text(json.dumps(stats,indent=2,sort_keys=True)+'\n',encoding='utf8')
if __name__=='__main__':run()
