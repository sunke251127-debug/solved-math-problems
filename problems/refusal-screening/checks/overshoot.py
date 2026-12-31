"""Adversarial tests near the strict bound and at overshooting rejoin scores.
The last main arc into v_T is worth more than one. Every generated system
has three internally disjoint paths reaching T, constructed independently.
"""
from pathlib import Path
import csv
from random import Random
from collections import Counter
from five_halves import screen
from oracle import build
OUT=Path(__file__).resolve().parent/'结果'
def witness(T,b,c,weight,loss,flip=False):
    assert 2<b<c<T and weight>=2
    # Main chain, two tied or near-tied off-prefix bypasses, two exits.
    # Renumber after construction so an optimal main chain is selected first.
    g=[{i+1:1} for i in range(2*T-2)]+[{}]
    g[T-2][T-1]=weight
    source={0:1,T-1:1}
    def chain(origin,length,target=None):
        H=[]
        for _ in range(length):
            u=len(g);g.append({});H.append(u)
            origin[u]=1;origin=g[u]
        if target is not None:origin[target]=1
        return H
    K=chain(source,b-1-loss,b-1)
    J=chain(g[0],c-2,c-1)
    D=chain(g[b-1],T-b+loss)
    E=chain(g[c-1],T-c)
    N=len(g)
    paths=[K+[b-1]+D,[0]+J+[c-1]+E,list(range(T-1,2*T-1))]
    seen=set()
    for path in paths:
        assert not set(path)&seen and len(path)==T
        seen.update(path)
        assert path[0] in source and all(v in g[u] for u,v in zip(path,path[1:]))
    if flip:return g+[source]
    order=list(range(2*T-1,N))+list(range(2*T-1))+[N]
    inverse={v:i for i,v in enumerate(order)}
    g.append(source)
    return [{inverse[v]:w for v,w in g[x].items()} for x in order]
def run():
    OUT.mkdir(exist_ok=True)
    cnt=Counter()
    table=[]
    for T in range(6,19):
        for b in range(3,T-1):
            for c in range(b+1,T):
                for weight in (2,4):
                    for loss in (0,1):
                        for tie in (False,True):
                            g=witness(T,b,c,weight,loss,tie)
                            info=screen(g,T,True)
                            assert info['distinct_source_gains']
                            assert len(info['asked'])<=max(2*T-2,(5*T-9)//2)
                            key=(sum(len(x)-2 for x in info['projection']),
                                 info['main']!=info['original'],info['special'] is not None)
                            cnt[key]+=1
                            if (T<=9 or (T<=14 and b==(T+1)//2 and c==T-1)):
                                _,fixed,clear,_,count=build(g,2,T,2*T-2+weight)
                                assert fixed(info['asked'])
                                clear()
                                table.append([T,b,c,weight,loss,int(tie),len(g)-1,
                                              len(info['asked']),*key,count])
    with (OUT/'overshoot.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow('T b c final_step prefix_loss tie vertices size M changed_nominal conditional_offer worlds'.split())
        w.writerows(table)
    with (OUT/'overshoot_all.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow('M changed_nominal conditional_offer cases'.split())
        for k,v in sorted(cnt.items()):w.writerow([*k,v])
    print('overshoot stress:',sum(cnt.values()),cnt,len(table),sum(r[-1] for r in table),flush=True)
if __name__=='__main__':run()
