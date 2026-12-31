"""Exact worst preliminary cost at fixed unrestricted preliminary cost.
No packages, no downloads. Each check has different access to information.
  plan() uses the proposed recurrence.
  suffix_oracle() enumerates arbitrary query sets, including deep guesses.
  profiles() constructs actual two-choice strict preferences and legal offers.
  build() in oracle.py performs minimax search without these structural rules.
"""
from functools import cache
from itertools import combinations
from math import comb
from collections import Counter
from pathlib import Path
import csv,json
from policies import Replies
from instances import Model,certify_instance
from oracle import build
from envelope import optimum
OUT=Path(__file__).resolve().parent/'结果'

@cache
def nodes(k,n):
    if k<=0 or n<=0:return 0
    return 1+nodes(k,n-1)+nodes(k-1,n-1)

@cache
def heavy(k,n,p,q):
    if k<=0 or n<=0:return 0
    if value(k,n,p-1)<=q:return 0
    return 1+heavy(k,n-1,p,q)+heavy(k-1,n-1,p,q)

@cache
def plan(k,n,p):
    if k<=0 or n<=0:return (0,0)
    if p==0:return (float("inf"),0)
    # Costs in a subtree can change only at these candidate thresholds.
    qs={0}
    if p>1:
        qs.update(value(a,h,p-1) for h in range(1,n+1)
                  for a in range(max(1,k-n+h),k+1))
    return min((q+heavy(k,n,p,q),q) for q in qs)

def value(k,n,p):return plan(k,n,p)[0]

def suffix_oracle(k,n):
    """Only negatives occurring along a path are allowed in this weak game.
    On each resulting word query all nodes AFTER the last negative only.
    The negative itself need not be queried. Off-path answers are positive.
    Masks index disjoint block labels, not individual students.
    """
    worlds=[]
    def visit(a,h,base,neg,needed):
        if not h:
            worlds.append((neg,needed));return
        visit(a,h-1,base+1,neg,needed|1<<base)
        if a>1:
            visit(a-1,h-1,base+1+nodes(a,h-1),neg|1<<base,0)
    visit(k,n,0,0,0)
    @cache
    def req(S):
        out=0
        for w in S:out|=worlds[w][1]
        return out
    @cache
    def trial(S,paid,p,b):
        missing=req(S)&~paid
        if not missing:return True
        if b<1 or p<1:return False
        if missing.bit_count()<=b:return True
        if any((worlds[w][1]&~paid).bit_count()>b for w in S) or p==1:return False
        # No restriction to any prescribed order. Contrasting worlds may
        # be separated by queries that are not themselves required.
        alive=missing
        for w in S:alive|=worlds[w][0]^worlds[S[0]][0]
        alive &= ~paid
        bits=[1<<i for i in range(alive.bit_length()) if alive>>i&1]
        for size in range(1,min(b,len(bits))+1):
            for batch in combinations(bits,size):
                mask=sum(batch)
                groups={}
                for w in S:groups.setdefault(worlds[w][0]&mask,[]).append(w)
                if all(trial(tuple(U),paid|mask,p-1,b-size) for U in groups.values()):return True
        return False
    S=tuple(range(len(worlds)))
    opt=[]
    for p in range(1,n+1):
        lo=-1;hi=req(S).bit_count()
        while hi-lo>1:
            mid=(lo+hi)//2
            if trial(S,0,p,mid):hi=mid
            else:lo=mid
        opt.append(hi)
    act=trial.cache_info().misses
    req.cache_clear();trial.cache_clear()
    return len(worlds),act,opt

def profiles(k,n):
    names=[];prefs=[];caps={'H':1};owner={'p':'H','dummy':'H'}
    groups={'H':[]}
    def layer(name,size,start,end=None):
        end=end or name
        if end not in groups:
            groups[end]=[]
            owner['I'+end]=end;caps[end]=0
        vertices=[]
        for j in range(size):
            u=len(names);nm=f'{name}_{j+1}';old='P'+nm
            names.append(nm);vertices.append(u);groups[end].append(u)
            owner[old]=end;caps[end]+=1
            prefs.append(['p' if start=='H' else 'I'+start,old])
        return end,vertices
    def build_tree(lab,a,h,start,end):
        assert a>=1 and h>=1
        to_y=end if h==1 else lab+'merge'
        to_f=to_y if a==1 or h==1 else lab+'beforeF'
        pair=[]
        for b in ['L','R']:
            g,mid=layer(lab+b+'m',a,start)
            _,ter=layer(lab+b+'t',a,g,to_f)
            pair.append((mid,ter))
        d={'k':a,'n':h,'gate':pair,'no':None,'yes':None,'x':pair[0][1][0]}
        if a>1:
            pre,d['heads']=layer(lab+'H',a+1,start)
            _,d['risk']=layer(lab+'R',a-1,pre,to_f)
            cnt=2*nodes(a-1,h-1)
            prev,X=layer(lab+'x',1,pre,None if cnt else to_y)
            d['x']=X[0];d['skip']=[]
            for j in range(cnt):
                prev,L=layer(lab+'S'+str(j),a+1,prev,to_y if j+1==cnt else None)
                d['skip'].append(L)
            if h>1:d['no']=build_tree(lab+'f',a-1,h-1,to_f,to_y)
        if h>1:d['yes']=build_tree(lab+'y',a,h-1,to_y,end)
        return d
    root=build_tree('A',k,n,'H','exit')
    z=len(names)
    names.append('dummy');prefs.append(['dummy'])
    g=[{} for _ in range(z+2)]
    for i,ps in enumerate(prefs[:-1]):
        group=owner[ps[0]]
        for u in ([z+1] if group=='H' else groups[group]):
            g[u][i]=1
    mod=Model(names,g,prefs,owner,caps,{})
    assert Counter(owner[ps[-1]] for ps in prefs)==caps
    assert len({ps[-1] for ps in prefs})==mod.n
    assert not {ps[0] for ps in prefs[:-1]} & {ps[-1] for ps in prefs}
    assert all(u==mod.n or u<v for u in range(len(g)) for v in g[u])
    @cache
    def lengths(v):
        if not g[v]:return {0}
        return {t+1 for i in g[v] for t in lengths(i)}
    T=2*nodes(k,n)
    assert lengths(mod.n)=={T}
    return mod,T,root

def screen(tx,node,p):
    if node is None:return
    assert p>=1
    _,q=plan(node['k'],node['n'],p)
    def prepare(u):
        if u is None or value(u['k'],u['n'],p-1)<=q:return set()
        return {u['x']} | prepare(u['yes']) | prepare(u['no'])
    Q=prepare(node)
    tx.pay(Q)
    while node and node['x'] in Q:
        node=node['no'] if node['k']>1 and node['x'] in tx.refused else node['yes']
    screen(tx,node,p-1)
def play(tx,node,free=False):
    if not node:return
    def take(L):
        for v in L:
            if tx.offer(v):return
        raise AssertionError('blocked transition')
    k=node['k'];x=node['x']
    if not free:assert x in tx.asked
    if k==1 or (not free and x in tx.refused):
        idx=int(k==1 and x in tx.refused)
        a,b=node['gate'][idx]
        if k==1 and idx==0 and not tx.offer(a[0]):
            a,b=node["gate"][1]
            take(a);take(b)
        elif k==1 and idx==0:take(b)
        else:take(a);take(b)
        play(tx,node['no'],free)
        play(tx,node['yes'],free or k>1)
    else:
        take(node['heads'])
        if tx.offer(x):
            for L in node['skip']:take(L)
        else:
            assert free
            take(node['risk'])
            play(tx,node['no'],True)
        play(tx,node['yes'],free)

def run():
    OUT.mkdir(exist_ok=True)
    def dump(fn,heads,rows):
        with (OUT/(fn+'.csv')).open('w',newline='',encoding='utf8') as fp:
            w=csv.writer(fp);w.writerow(heads.split());w.writerows(rows)
    aux=[];data=[];rows=[]
    for k in range(1,13):
        for n in range(1,17):
            N=nodes(k,n)
            assert N==sum(comb(n,j) for j in range(1,k+1))
            for p in range(1,n+1):
                val,q=plan(k,n,p)
                if k==2:assert val==optimum(n,p)
                if k==1:assert val==n
                if k>1:assert (val==n)==(p>=n)
                if p==1:assert val==N
                if k>=n:
                    lo,extra=divmod(n,p)
                    assert val==(p-extra)*((1<<lo)-1)+extra*((1<<(lo+1))-1)
                if n<=6:
                    # All integral residual budgets, independent of our candidate list.
                    assert val==min(t+heavy(k,n,p,t) for t in range(N+1))
                rows.append([k,n,p,N,val,q])
    dump('universal','r b p tree_nodes Bp continuation_cap',rows)
    for k,n in [(1,6),(2,5),(3,3),(3,4),(4,4),(5,4),(3,2),(2,3),(2,4),(4,3)]:
        w,cost,real=suffix_oracle(k,n)
        print('suffix',k,n,nodes(k,n),w,cost,real,flush=True)
        assert real==[value(k,n,p) for p in range(1,n+1)]
        aux.append([k,n,nodes(k,n),w,cost,' '.join(map(str,real))])
    dump('suffix','r b tree_nodes words states exact_costs',aux)
    for k,n in [(1,5),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(4,1),(4,2),(2,5)]:
        mod,T,root=profiles(k,n)
        if (k,n) in ((3,2),(3,3)):
            (OUT/f'universal_r{k}_b{n}.json').write_text(json.dumps(mod.render(),indent=2)+'\n',encoding='utf8')
        prefixes='-'
        if T<=10:
            prefixes,L=certify_instance(mod)
            assert L==T
        worst=[0]*n;N=0
        for m in range(k+1):
            for f in combinations(range(mod.n),m):
                N+=1
                for p in range(1,n+1):
                    tx=Replies(mod,set(f))
                    screen(tx,root,p)
                    play(tx,root)
                    assert tx.score==T and len(tx.batches)<=p
                    worst[p-1]=max(worst[p-1],len(tx.asked))
        assert worst==[value(k,n,p) for p in range(1,n+1)]
        print('profile',k,n,mod.n,T,N,prefixes,worst,flush=True)
        ex=[]
        if k<=3 and n<=2:
            least,_,clear,*_=build(mod.graph,k,T)
            ex=[least(mode) for mode in range(n+1)]
            assert ex==[n]+worst
            clear()
        print('oracle',ex,flush=True)
        data.append([k,n,mod.n,T,N,prefixes,' '.join(map(str,worst)),' '.join(map(str,ex)) or '-'])
    dump('universal_profiles','r b n T worlds prefixes replay_B1_to_Bb exact_A_and_B',data)

if __name__=='__main__':run()
