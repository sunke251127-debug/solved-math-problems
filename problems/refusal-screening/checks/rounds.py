"""Tight round tradeoff on separated arms, checked on realized rankings.
c head comparisons in one batch split an interval into c+1 consecutive pieces.
z final marks pay one query in each remaining hard arm.
"""
from itertools import combinations
from math import prod,comb
from pathlib import Path
from functools import cache
from random import Random
import csv
from instances import Model,certify_instance
from oracle import build
from policies import Replies
OUT=Path(__file__).resolve().parent/'结果'

def balance(b,p):
    a,j=divmod(b+p-1,p)
    return [a+1]*j+[a]*(p-j)
def factors(r,p):
    for b in range(1,r+1):
        q=balance(b,p)
        if prod(q)>=r:return q
    raise ValueError

@cache
def mixed(b,p):
    if p==0:return 0
    return max(s+(c+1)*mixed(b-s-c,p-1) for c in range(b+1) for s in range(b-c+1))

def make(r,h):
    caps={'H':1}
    owner={'p':'H','dummy':'H'}
    prefs=[];names=[];edges=[];arms=[];heads=[]
    roots={}
    def layer(prev,n,pre,label):
        ix=[]
        sup='S'+label
        caps[sup]=n
        for j in range(n):
            u=len(names)
            names.append(label+'_'+str(j))
            ix.append(u)
            p='P'+str(u)
            owner[p]=sup
            prefs.append([pre,p])
            edges.append({})
            if prev is None: roots[u]=1
            else:
                for a in prev: edges[a][u]=1
        x='X'+label
        owner[x]=sup
        return ix,x
    for i in range(r+1):
        a='A'+str(i)+'_'
        k=r-i
        prev,x=layer(None,1,'p',a+'H')
        heads.append(prev[0])
        gates=[]
        for j in range(h):
            prev,x=layer(prev,k+1,x,a+'G'+str(j))
            gates.append(prev)
        pairs=[]
        for j in range(2 if k else 1):
            mid,f=layer(prev,max(1,k),x,a+'M'+str(j))
            end,_=layer(mid,max(1,k),f,a+'T'+str(j))
            pairs.append((mid,end))
        arms.append((gates,pairs))
    names.append('dummy')
    prefs.append(['dummy'])
    edges.extend([{},roots])
    return Model(names,edges,prefs,owner,caps,{}),heads,arms

def try_first(tx,choices):
    for v in choices:
        if v not in tx.refused and tx.offer(v):return v
    raise AssertionError((choices,tx.refused))

def plan(tx,heads,arms,fac):
    r=len(heads)-1
    low,high=0,r-1
    for c in fac[:-1]:
        n=high-low+1
        pivots=[low+(j*n)//min(n,c)-1 for j in range(1,min(n,c))]
        tx.pay({heads[i] for i in pivots})
        for i in pivots:
            if heads[i] not in tx.refused:
                high=i
                break
            low=i+1
    assert high-low+1<=fac[-1]
    tx.pay({arms[i][1][0][1][0] for i in range(low,high+1)})
    first=try_first(tx,heads)
    i=heads.index(first)
    gates,pairs=arms[i]
    for group in gates:try_first(tx,group)
    if i==r or i<low:
        mid,end=pairs[0]
        try_first(tx,mid);try_first(tx,end)
    elif i<=high:
        mark=pairs[0][1][0]
        if mark not in tx.refused:
            for v in pairs[0][0]:
                if tx.offer(v):
                    if not tx.offer(mark):raise AssertionError
                    return
        mid,end=pairs[1]
        try_first(tx,mid);try_first(tx,end)
    else: raise AssertionError

def run():
    rng=Random(31291)
    scores=[]
    for b in range(21):
        for p in range(1,12): assert prod(balance(b,p))==mixed(b,p)
    for r in range(1,101):
        obs=[sum(factors(r,p))-p+1 for p in [1,2,3,4,10]]
        assert obs[0]==r and obs[-1]==1+(r-1).bit_length()
        assert (obs[1]+1)**2>=4*r and obs[1]**2<4*r
        scores.append([r,*obs])
    table=[]
    for r in [1,2,3,4,6,9,16]:
        H=r
        g,heads,arms=make(r,H)
        count='-'
        if r<=3:
            count,L=certify_instance(g)
            assert L==r+3
        queries=[factors(r,p) for p in range(1,min(5,r)+1)]
        peak=[0]*len(queries)
        cases=0
        if r<=3:
            worlds=(F for k in range(r+1) for F in combinations(range(g.n),k))
        else:
            worlds=[tuple(heads[:j]) for j in range(r+1)]
            if r<=9:
                worlds.extend(F for k in range(r+1) for F in combinations(heads,k))
            worlds.extend(tuple(rng.sample(range(g.n),rng.randrange(r+1))) for _ in range(1000))
        for F in worlds:
            cases+=1
            for h,fac in enumerate(queries):
                tx=Replies(g,set(F)); plan(tx,heads,arms,fac)
                peak[h]=max(peak[h],len(tx.asked))
                assert tx.score==H+3 and len(tx.batches)<=h+1
        assert peak==[sum(q)-len(q)+1 for q in queries]
        ex='-'
        if r<=2:
            least,_,clear,_,_=build(g.graph,r,H+3)
            ex=least(0)
            assert ex==1 and least(1)==r and least(2)==sum(factors(r,2))-1
            clear()
        row=[r,H,g.n,count,'all' if r<=3 else 'stress',cases,ex,' '.join(map(str,peak))]
        table.append(row)
        print(row,flush=True)
    for name,fields,data in [('rounds','r B1 B2 B3 B4 B10',scores),
                             ('arms','r height n prefixes coverage tested A_exact replay_peaks',table)]:
        with (OUT/(name+'.csv')).open('w',newline='',encoding='utf-8') as fh:
            w=csv.writer(fh);w.writerow(fields.split());w.writerows(data)

if __name__=='__main__':run()
