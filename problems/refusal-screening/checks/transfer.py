"""Check the new reduction against Yoo's *actual* branching tree.
Reference: J.-h. Yoo, Zenodo 24983454, pp. 6-7. There is rejection credit.
All real branching prefixes, private probes and their contribution rules
are created BEFORE the virtual embedding and have disjoint identifiers.
"""
from pathlib import Path
import csv
from math import comb
from itertools import combinations
OUT=Path(__file__).resolve().parent/'结果'
def covering(f,a):
    branches=set();private=set()
    def rec(v,t,u):
        if u==f:
            private.update((v,j) for j in range(a-len(v)))
            return
        if t==a-f:return
        branches.add(v)
        rec(v+'S',t+1,u);rec(v+'R',t,u+1)
    rec('',0,0)
    assert len(private)==comb(a,f+1)
    assert len(branches|private)==comb(a+1,f+1)-1
    def sources(demand,reject):
        v,j=demand
        if demand not in reject:yield demand
        for i,x in enumerate(v):
            p=v[:i]
            if ('R' if p in reject else 'S')!=x:yield p
    return branches,private,sources

def certify(f,a):
    n=a-f
    B,P,sources=covering(f,a)
    group={};branch={};want={};taken=set()
    def claim(t,demand,S):
        assert t not in group and demand in P
        assert not taken.intersection(S) and S.issubset(B|P)
        group[t]=S;want[t]=demand;taken.update(S)
    def make(t,w,k):
        if len(t)==n:return
        assert k>=2 and w in B and w.count('S')==len(t) and w.count('R')+k==f+1
        branch[t]=w
        v=w+'R'*(k-1);D=(v,0)
        claim(t,D,{w+'R'*j for j in range(k-1)}|{D})
        make(t+'S',w+'S',k)
        if k>2:make(t+'R',w+'RS',k-1)
        else:
            for j in range(1,n-len(t)):
                D=(v,j)
                claim(t+'R'+'S'*(j-1),D,{D})
    make('','',f+1)
    assert len(group)==sum(comb(n,i) for i in range(1,f+2))
    checks=0;words=0
    for d in range(f+1):
        for where in combinations(range(n),d):
            t=''.join('R' if j in where else 'S' for j in range(n))
            reject={branch[t[:j]] for j in where}
            assert len(reject)==d
            for j in range(0 if not d else where[-1]+1,n):
                key=t[:j]
                s=set(sources(want[key],reject))
                assert s and s.issubset(group[key]),(a,f,t,key,want[key],s-group[key])
                checks+=1
            words+=1
    return (f,a,n,len(B),len(P),len(taken),len(group),words,checks)
def run():
    OUT.mkdir(exist_ok=True)
    rows=[certify(f,f+n) for f in range(1,6) for n in range(1,11)]
    print('transfer',len(rows),*(sum(row[i] for row in rows) for i in (-3,-2,-1)),flush=True)
    with (OUT/'transfer.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow('f a n branches demands reserved groups words suffix_checks'.split());w.writerows(rows)
if __name__=='__main__':run()
