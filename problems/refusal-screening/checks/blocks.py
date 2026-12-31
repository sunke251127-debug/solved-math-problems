"""One-batch composition across disjoint components, including d=1."""
from pathlib import Path
from itertools import combinations
from math import comb
from instances import Model,subdivision,certify_instance
from policies import one_value,one_set,fallback,Replies
from oracle import build
import csv
OUT=Path(__file__).resolve().parent/'结果'
def build_components(ms,d):
    names=[];prefs=[];g=[];root={};X={};parts=[]
    owner={'p':'H','dummy':'H'}
    caps={'H':1}
    for z,m in enumerate(ms):
        pre=f'{z+1}_'
        local=subdivision(m-2,d)
        a=len(names)
        parts.append(list(range(a,a+m)))
        names.extend(pre+s for s in local.names[:-1])
        prefs.extend([p if p=='p' else pre+p for p in row] for row in local.prefs[:-1])
        owner.update({pre+p:pre+h for p,h in local.owner.items() if h!='H'})
        caps.update({pre+h:w for h,w in local.capacities.items() if h!='H'})
        g.extend({a+j:w for j,w in adj.items()} for adj in local.graph[:-2])
        root.update({a+j:w for j,w in local.graph[-1].items()})
        X.update({(a+i,a+j):tuple(a+x for x in row) for (i,j),row in local.private.items()})
    names.append('dummy');prefs.append(['dummy']);g.extend([{},root])
    return Model(names,g,prefs,owner,caps,X),parts

def solve(ms,d):
    costs=[m-1+d*comb(m,2) for m in ms]
    f=[one_value(m-2,d)[0] for m in ms]
    return min((sum(costs)-c+f[i],i) for i,c in enumerate(costs))

def policy(ms,d,X,parts,tx):
    value,j=solve(ms,d)
    Q=one_set(parts[j],d,X)
    for z,group in enumerate(parts):
        if z==j:continue
        Q.update(group[1:])
        for e in combinations(group,2):Q.update(X[e])
    assert len(Q)==value
    tx.pay(Q)
    for z,group in enumerate(parts):
        if z==j:continue
        for i,k in combinations(group,2):
            arm=(i,*X[i,k],k)
            if tx.refused.intersection(arm):continue
            if tx.offer(i):
                for v in arm[1:]: assert tx.offer(v)
                return
    assert len(tx.refused)>=sum(m-1 for z,m in enumerate(ms) if z!=j)
    fallback(parts[j],X,tx,sum(ms)-len(ms)-1)

def run():
    OUT.mkdir(exist_ok=True)
    rows=[]
    for d,ms in [(1,[3]),(1,[4]),(1,[5]),(1,[2,2]),(1,[2,3]),(1,[3,3]),(1,[3,4]),
                  (1,[4,4]),(1,[4,5]),(1,[2,2,3]),(2,[2,2]),(2,[2,3]),(2,[3,3]),(2,[3,4])]:
        g,parts=build_components(ms,d)
        r=sum(ms)-len(ms)-1
        count,L=certify_instance(g)
        assert L==1+(max(ms)-1)*(d+2)
        V=solve(ms,d)[0]
        N=0
        for k in range(r+1):
            for F in combinations(range(g.n),k):
                tx=Replies(g,set(F)); N+=1
                policy(ms,d,g.private,parts,tx)
                assert tx.score>=d+3 and len(tx.asked)==V
        ex='-'
        if g.n<=14:
            least,_,clear,*_=build(g.graph,r,d+2)
            ex=least(1)
            clear()
            assert ex==V
        row=[d,'+'.join(map(str,ms)),g.n,r,count,N,V,ex]
        rows.append(row);print(row,flush=True)
    with (OUT/'blocks.csv').open('w',newline='',encoding='utf8') as fp:
        w=csv.writer(fp)
        w.writerow('d cores n r prefixes worlds B1_formula B1_exact'.split())
        w.writerows(rows)
if __name__=='__main__':run()
