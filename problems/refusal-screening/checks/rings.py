"""Ordered odd cycles represented by strict rankings, and optimal one-/two-batch policies.
All cost statements here target the first two student moves, not the no-refusal optimum.
"""
from itertools import product,combinations
from pathlib import Path
from instances import Model,certify_instance
from policies import Replies
from oracle import build
import csv
OUT=Path(__file__).resolve().parent/'结果'

def instance(ks):
    assert all(k>=1 for k in ks)
    n=sum(2*k+1 for k in ks)
    names=['V'+str(i+1) for i in range(n)]+['D']
    owner={'p':'H','dummy':'H'}
    caps={'H':1}
    g=[{} for _ in range(n+1)]+[dict.fromkeys(range(n),1)]
    prefs=[]
    rings=[]
    for k in ks:
        a=len(prefs)
        ring=list(range(a,a+2*k+1))
        rings.append(ring)
        for pos,i in enumerate(ring):
            preds=([i-1] if pos else [])+([a] if pos==2*k else [])
            owner['P'+str(i)]=names[i]
            caps[names[i]]=1
            prefs.append(['P'+str(u) for u in preds]+['p','P'+str(i)])
            for u in preds: g[u][i]=len(preds)+1-preds.index(u)
    prefs.append(['dummy'])
    return Model(names,g,prefs,owner,caps,{}),rings

def policy(rings,mode,tx):
    # Hold one largest ring in reserve. Query every other ring before any offers.
    last=max(rings,key=len)
    other=[c for c in rings if c is not last]
    q=set(last[3::2])
    for c in other: q.update(c[1:] if mode==1 else c[1::2])
    tx.pay(q)
    options=[]
    if mode==1:
        for c in other:
            for i in c:
                for j in tx.g[i]:
                    if j not in tx.refused: options.append((i,j))
    else:
        batch=set()
        for c in other:
            unavailable=set()
            for i,j in zip(c[::2],c[1::2]):
                if j in tx.refused: unavailable.add(j)
                else:
                    options.append((i,j))
                    unavailable.add(i)
            i,j=next((i,j) for i in c if i not in unavailable for j in tx.g[i] if j not in unavailable)
            if j not in tx.asked: batch.add(j)
            options.append((i,j))
        tx.pay(batch)
    for i,j in options+list(zip(last[2::2],last[3::2])):
        if i not in tx.refused and j not in tx.refused and tx.offer(i):
            if not tx.offer(j): raise AssertionError
            return
    if tx.offer(last[0]):
        if not (tx.offer(last[1]) or tx.offer(last[-1])): raise AssertionError
    else:
        # The failure allowance has been exhausted.
        i,j=next((i,j) for i in last if i not in tx.refused for j in tx.g[i] if j not in tx.refused)
        if not tx.offer(i) or not tx.offer(j): raise AssertionError

def run():
    OUT.mkdir(exist_ok=True)
    rows=[]
    for ks in [(1,),(2,),(3,),(4,),(1,1),(1,2),(2,2),(2,3),(3,3),(1,1,2),(1,2,2),(2,2,2)]:
        r=sum(ks)+len(ks)-1
        g,rings=instance(ks)
        p,L=certify_instance(g)
        q1=2*sum(ks)-max(ks)-1
        q2=r-1
        counts=[0,0,0]
        for z in range(r+1):
            for bad in combinations(range(g.n),z):
                counts[0]+=1
                for k in [1,2]:
                    tx=Replies(g,set(bad))
                    policy(rings,k,tx)
                    assert tx.score>=2 and len(tx.moves)==2 and len(tx.batches)<=k
                    counts[k]=max(counts[k],len(tx.asked))
        assert counts[1:]==[q1,q2]
        exact=['-']*3
        if g.n<=15:
            least,_,clear,_,_=build(g.graph,r,2)
            exact=[least(0),least(1),least(2) if g.n<=11 else '-']
            assert exact[:2]==[q2,q1] and exact[2] in ['-',q2]
            clear()
        row=['+'.join(map(str,ks)),g.n,r,p,*counts,*exact]
        rows.append(row)
        print(row,flush=True)
    with (OUT/'cycles.csv').open('w',newline='',encoding='utf-8') as fh:
        w=csv.writer(fh)
        w.writerow('k_values n_with_dummy r prefixes worlds B1_replay B2_replay A_exact B1_exact B2_exact'.split())
        w.writerows(rows)
if __name__=='__main__': run()
