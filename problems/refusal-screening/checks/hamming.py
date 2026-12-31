"""Audit of the gain-three note. Uses only Python integers and explicit fixed worlds.
The core graph has independence number exactly two. Indices 0..m-1 are cores.
"""
from pathlib import Path
from itertools import combinations
from math import comb
from fractions import Fraction as Q
from functools import lru_cache
import csv
from oracle import build

def support(m,edges,d):
    g=[{} for _ in range(m+d*len(edges)+1)]
    g[-1]={i:1 for i in range(m)}
    priv={}
    for k,(i,j) in enumerate(edges):
        b=tuple(range(m+d*k,m+d*(k+1)))
        priv[i,j]=b
        for v,w in zip((i,)+b,b):g[v][w]=1
        g[b[-1]][j]=2
    return g,priv

def graphcases(m):
    pairs=list(combinations(range(m),2))
    triples=[sum(1<<pairs.index(p) for p in combinations(t,2)) for t in combinations(range(m),3)]
    for mask in range(1,1<<len(pairs)):
        if not any(t&mask==t for t in triples):
            yield [p for k,p in enumerate(pairs) if not mask>>k&1]

def conflicts(g):
    E=set(g)
    for j,e in enumerate(g):
        for i,f in enumerate(g[:j]):
            if len(set(e+f))==4 and sum(h in E for h in combinations(sorted(e+f),2))==2:
                yield i,j

def left(g,conf):
    adj=[0]*len(g)
    for i,j in conf:
        adj[i]|=1<<j
        adj[j]|=1<<i
    @lru_cache(None)
    def solve(a):
        if not a:return 0
        v=(a&-a).bit_length()-1
        b=a^(1<<v)
        return max(solve(b),1+solve(b&~adj[v]))
    return solve((1<<len(g))-1)

def audit(m,edges,d,conf,full):
    r=m-3
    g,P=support(m,edges,d)
    sols=bad=valid=worlds=0
    if m<=5 and conf:
        least,fixed,clear,nodes,size=build(g,r,d+2)
        for i,j in conf:
            for x in P[edges[i]]:
                for y in P[edges[j]]:
                    # Maximal bad list. The solver may offer to any available neighbor.
                    assert not fixed(tuple(z for z in nodes if z!=x and z!=y))
                    bad+=1
        if d==1 or m==4:
            b=least(1)
            assert max(d*(len(edges)-left(edges,conf)),d*r)<=b<=min((d+2)*r,len(nodes))
            sols+=1
        clear()
    D=max(m-1-sum(v in e for e in edges) for v in range(m))
    for h in range(3,m+1):
        for S in combinations(range(m),h):
            a=S[0]
            G=[i for i in S[1:] if (a,i) in P]
            Q=[i for i in S[1:] if (a,i) not in P]
            bkup=list(combinations(Q,2))[:max(0,len(Q)-1)]
            ask=set(x for e in bkup for x in P[e])
            for i in G:ask.update(P[a,i][1:])
            assert m+len(ask)<=m+(d-1)*(m-1)+D
            assert len(G)+len(bkup)>h-3
            valid+=1
            if not full:continue
            # Any additional failure outside the bridges whose endpoints survive is harmless.
            for t in range(h-2):
                for F in combinations([x for e in combinations(S,2) if e in P for x in P[e]],t):
                    failed=set(F)
                    paid=failed&ask
                    e=next((e for e in bkup if paid.isdisjoint(P[e])),None)
                    if e is None:
                        e=next(((a,i) for i in G if paid.isdisjoint(P[a,i][1:]) and
                                 P[a,i][0] not in failed),None)
                    assert e is not None and failed.isdisjoint(P[e])
                    worlds+=1
    return sols,bad,valid,worlds

def verifycube():
    z=Q(81,80)
    c=(z**6+z**-6)*(1+z**3)/z**2
    assert c<Q(3987,1000)
    assert (1+Q(5,4)**3)/Q(5,4)**2<Q(19,10)
    rows=[]
    for k in range(1,19):
        big=(1<<k)-1
        holes=0
        for D in range(1<<k):
            t=D.bit_count()
            w=(big^D)
            y=D
            for _ in range(t//2):
                u=y&-y
                y^=u
                w|=u
            assert min(w.bit_count(),(w^D).bit_count())==k-((t+1)//2)
            holes+=int(3*t>2*k)
            if k<=8:
                for v in range(1<<k):
                    if 3*min(v.bit_count(),(v^D).bit_count())<=2*k:
                        assert 6*(v^w).bit_count()+3*t+3>=2*k
        assert holes==sum(comb(k,i) for i in range(2*k//3+1,k+1))
        assert holes<Q(19,10)**k
        rows.append([k,1<<k,holes,((1<<k)-1-holes)*(1<<(k-1))])
    return rows

def main():
    out=Path(__file__).resolve().parent/'结果'
    out.mkdir(exist_ok=True)
    rows=[]
    for m in (4,5,6):
        for d in (1,2):
            a=[0]*7
            for j,g in enumerate(graphcases(m)):
                conf=list(conflicts(g))
                counts=audit(m,g,d,conf,m<6 or j%53==0)
                a=[x+y for x,y in zip(a,(1,int(bool(conf)),len(conf),*counts))]
            print(m,d,a,flush=True)
            rows.append([m,d,*a])
    # All 2^k difference masks for each of the indicated dimensions.
    for name,labels,data in [('bridge_graphs','m d graphs conflicting_graphs pairs exact_opt bad_lists core_cases private_cases',rows),
                             ('bridge_cubes','dimension vertices nonneighbors edges',verifycube())]:
        with (out/(name+'.csv')).open('w',newline='',encoding='utf8') as f:
            w=csv.writer(f)
            w.writerow(labels.split())
            w.writerows(data)
    print('Hamming bridge checks passed.',flush=True)
if __name__=='__main__':
    main()
