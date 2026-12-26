"""Exact enumeration from weighted incidence trees. Symbol 0 represents F.
A rooted region is (label, parent deficit, sorted child joints). A joint is
(deficit on the root side, sorted child regions). Deficit means 1-w.
One arm may have deficit 2 and weight -1 in a degree-three junction.
"""
import argparse,gzip,hashlib,json
from pathlib import Path
from itertools import combinations,permutations,product
from collections import Counter,defaultdict
from functools import lru_cache
from terminal import *
from splice import pieces,patterns
from chain import chain,H
from catalogue import key,restore

def defect(x):return 2 if x in (2,4) else 1 if x in (5,7) else 0
def q(x):return x or 4
def dmin(x):return max(0,(x-6+4*defect(x)+1)//2)
def weak(n,m):
    if n<0:return
    if m==0:
        if n==0:yield ()
    elif m==1:
        yield (n,)
    else:
        for a in range(n+1):
            for t in weak(n-a,m-1):yield (a,*t)

def hypertrees(pat):
    n=len(pat)
    pairs=list(combinations(range(n),2))
    triples=[B for B in combinations(range(n),3) if sum(bool(defect(pat[i])) for i in B)==1]
    for t in range((n-1)//2+1):
        for stars in combinations(triples,t):
            for simple in combinations(pairs,n-1-2*t):
                J=stars+simple
                parts=[{v} for v in range(n)]
                for X in J:
                    U=[A for A in parts if A.intersection(X)]
                    if len(U)!=len(X):break
                    parts=[A for A in parts if not A.intersection(X)]+[set.union(*U)]
                else:
                    assert len(parts)==1
                    yield J

def score_limit(k,pat):
    for extra in weak((k-3)%4-sum(map(dmin,pat)),len(pat)):
        loss=tuple(dmin(p)+a for p,a in zip(pat,extra))
        yield tuple(2*d+6-q(p)-4*defect(p) for p,d in zip(pat,loss))

def canonical(pat,J,E):
    n=len(pat)
    links=[tuple(j for j,U in enumerate(J) if v in U) for v in range(n)]
    if any(len(links[i])>q(p) or E[i]>sum(len(J[j])-1 for j in links[i]) or
            (p==0 and (len(links[i])>E[i] or len(links[i])<2))
            for i,p in enumerate(pat)):return
    # z(i,j) is forced by the supply on the i-component after deleting i--j.
    @lru_cache(None)
    def z(i,j):
        return E[i]-sum((len(J[h])-1)-sum(z(u,h) for u in J[h] if u!=i)
                     for h in links[i] if h!=j)
    for j,U in enumerate(J):
        if any(z(i,j)<(pat[i]==0) or z(i,j)>=len(U) for i in U):return
        assert sum(z(i,j) for i in U)==len(U)-1
    @lru_cache(None)
    def root(i,parent):
        branches=[];heights=[]
        for j in links[i]:
            if j==parent:continue
            family=[root(v,j) for v in J[j] if v!=i]
            heights.append(sum(sz for sz,tree in family))
            branches.append((z(i,j),tuple(sorted(tree for sz,tree in family))))
        return 1+sum(heights),(pat[i],z(i,parent) if parent>=0 else -1,tuple(sorted(branches)))
    # A root chosen equivariantly by smallest largest branch, then largest degree.
    def rank(i):
        A=[sum(root(u,j)[0] for u in J[j] if u!=i) for j in links[i]]
        return (max(A,default=0),-len(A),root(i,-1)[1])
    return min(rank(i) for i in range(n))[-1]

def skeleton(k,pat):
    if sum(dmin(x) for x in pat)>(k-3)%4:return []
    return sorted({U for J in hypertrees(pat) for E in score_limit(k,pat) if (U:=canonical(pat,J,E))})

def display(R):
    x,z,L=R
    name=('F' if x==0 else str(x))+('^'+str(1-z) if z!=-1 else '')
    if not L:return name
    return name+'['+','.join(str(1-a)+':'+('+'.join(display(c) for c in B)) for a,B in L)+']'

def test(k):
    print(k,flush=True)
    count=0
    for pat in patterns(k):
        X=skeleton(k,pat)
        print('   ',pat,len(X),flush=True)
        if k<10 or k==11:
            for R in X:print('   ',display(R),flush=True)
        count+=len(X)
    print(k,count,'trees',flush=True)


# Each child footprint is kept in the coordinate frame of its first contact.
# The parent cap stays in place. Disjointness includes all six neighbouring cells.
from splice import Piece

@lru_cache(None)
def available(x,target):
    if x<10:return tuple(Y for Y in pieces(x) if Y.mini>=target)
    book=json.loads((ROOT/'data'/f'regions{x}.json').read_text(encoding='utf8'))['list']
    return tuple(Piece(x,dec(data['shape']),i) for i,data in enumerate(book) if data['k']>=target)

@lru_cache(None)
def assignments(x,zlist):
    total=q(x)-sum(zlist)
    assert total%2==0
    target=total//2
    out=[]
    for X in available(x,target):
        src=sum(1<<t for t in X.ends if X.sign[t].i%2)
        for L in permutations(X.ends,len(zlist)):
            if src.bit_count()-sum(z for v,z in zip(L,zlist) if src>>v&1)!=target:continue
            ports=sum(1<<i for i in L)
            neg=sum(1<<i for i,z in zip(L,zlist) if z==2)
            unit=sum(1<<i for i,z in zip(L,zlist) if z==0)
            def score(a,m):
                active=~(a^src)
                return (m&~ports).bit_count()+(unit&active).bit_count()-(neg&active).bit_count()
            if all(score(a,m)>=target for a,m in X.rows):
                out.append((X,tuple(X.sign[v] for v in L)))
    return out

def merge(pool):
    if not pool:yield frozenset();return
    if not all(pool):return
    pool=sorted(pool,key=len)
    def rec(i,D,forbid):
        if i==len(pool)-1:
            for S in pool[i]:
                if S.isdisjoint(forbid):yield D|S
            return
        for S in pool[i]:
            if S.isdisjoint(forbid):yield from rec(i+1,D|S,forbid|closed(S))
    yield from rec(0,frozenset(),frozenset())

@lru_cache(None)
def attached(branches):
    # The subtree at a joint carries no other link to the parent.
    A=Site(O,0).cap()
    W=set()
    groups=[orientations(B) for B in branches]
    if not all(groups):return ()
    for T,U in layouts(1+len(branches)):
        for sites in permutations(U):
            pool=[]
            for p,L in zip(sites,groups):
                ban=closed(T)-{p.p}
                sets=[S for X in L if (S:=transform(X,O,0,p.p,p.i)).isdisjoint(ban)]
                pool.append(sets)
            for S in merge(pool):
                if near(O).isdisjoint(S) and O not in S:W.add((T-A)|S)
    return tuple(sorted(W,key=sorted))

@lru_cache(80)
def choices(base,p,branches):
    ban=closed(base-p.cap())
    return tuple(S for U in attached(branches) if (S:=transform(U,O,0,p.p,p.i)).isdisjoint(ban))

def combinations_at(R):
    x,z,links=R
    parent=z>=0
    demand=((z,) if parent else ())+tuple(j for j,B in links)
    for X,L in assignments(x,demand):
        W=L[int(parent):]
        if any(links[i]==links[i-1] and W[i].p<W[i-1].p for i in range(1,len(W))):continue
        pool=[choices(X.S,p,B) for p,(_,B) in zip(W,links)]
        if not all(pool):continue
        yield X,L,pool

@lru_cache(None)
def orientations(R):
    assert R[1]>=0
    W=set()
    for X,L,pool in combinations_at(R):
        u=L[0]
        for Y in merge(pool):
            S=(X.S-u.cap())|Y
            for ref in (False,True):W.add(transform(S,u.p,u.i,O,0,ref))
    return tuple(sorted(W,key=sorted))

def raw(R):
    assert R[1]==-1
    for X,L,pool in combinations_at(R):
        for Y in merge(pool):yield X.S|Y

def space(R):
    from math import prod
    return sum(prod(len(x) for x in pool) for X,L,pool in combinations_at(R))

def reset():
    attached.cache_clear()
    choices.cache_clear()
    orientations.cache_clear()

def name(k,pat):
    return 'k'+str(k)+'_'+'-'.join(str(v or 'F') for v in pat)

def run(k,mode,target=None,which=None):
    assert 3<=k<=12
    data={}
    for pat in patterns(k):
        label=name(k,pat)
        if which and which!=label:continue
        trees=skeleton(k,pat)
        seen=set();rows=[]
        n=0
        for R in trees:
            earlier=len(seen);estimate=space(R)
            print(label,display(R),'unfiltered',estimate,end=' ',flush=True)
            if mode=='estimate':
                n+=estimate;print(flush=True)
            else:
                placed=0
                for U in raw(R):
                    assert len(U)==H(k)
                    seen.add(key(U));placed+=1
                print(placed,'placed, unique',len(seen)-earlier,flush=True)
                rows.append(dict(root=display(R),potential=estimate,placed=placed,optimal=len(seen)-earlier))
                n=len(seen)
            reset()
        print(label,n,flush=True)
        if mode=='estimate':continue
        if mode=='compare':
            src=ROOT/'data'/'optimal'/(label+'.txt.gz')
            expected=gzip.decompress(src.read_bytes()).decode().splitlines()
            assert {key(dec(line)) for line in expected if line}==seen
        output=b''.join(sorted(seen))
        data[label]=dict(total=len(seen),sha256=hashlib.sha256(output).hexdigest(),trees=rows)
        if mode=='save':
            assert target is not None
            target.mkdir(exist_ok=True,parents=True)
            (target/(label+'.bin.gz')).write_bytes(gzip.compress(output,compresslevel=5,mtime=0))
            (target/(label+'.json')).write_text(json.dumps(data[label],indent=2)+'\n',encoding='utf8')
        if mode=='check':
            assert target is not None
            assert output==gzip.decompress((target/(label+'.bin.gz')).read_bytes())
            assert data[label]==json.loads((target/(label+'.json')).read_text(encoding='utf8'))
        del output
    if mode!='estimate':
        print(k,sum(v['total'] for v in data.values()),'PASS',flush=True)
    return data

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['trees','estimate','count','compare','check','save'])
    parser.add_argument('k',nargs='+',type=int)
    parser.add_argument('--folder',type=Path,default=ROOT/'data'/'trees')
    parser.add_argument('--only')
    args=parser.parse_args()
    for k in args.k:
        if args.mode=='trees':test(k)
        else:run(k,args.mode,args.folder,args.only)
