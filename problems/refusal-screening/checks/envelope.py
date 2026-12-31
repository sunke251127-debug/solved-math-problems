"""Finite round envelope at two refusals. Unweighted, strict two-choice instances.
No random sampling is used in this file. The stage check uses the actual
minimax offer solver, independently of the round formula.
"""
from pathlib import Path
from math import comb,isqrt,ceil
from itertools import combinations
from functools import cache
from collections import Counter
import csv,json
from instances import Model,certify_instance
from policies import Replies
from oracle import build
OUT=Path(__file__).resolve().parent/'结果'

def cap(p,t):
    return (p-1)*(t+1)+(1+isqrt(1+8*t))//2
def optimum(b,p):
    lo=-1;hi=comb(b,2)
    while lo+1<hi:
        z=(lo+hi)//2
        if cap(p,z)>=b:hi=z
        else:lo=z
    return b+hi

def staged(b,local=False):
    """A combined group is formed at each stage end. Every next student
    requests an idle project of exactly one preceding group."""
    assert b>=1
    names=[];prefs=[];caps={'H':1};owner={'p':'H','dummy':'H'}
    stages=[];groups={'H':[]}
    def layer(name,k,start,end=None):
        end=end or name
        if end not in groups:
            groups[end]=[]
            owner['I'+end]=end;caps[end]=0
        vertices=[]
        for j in range(k):
            u=len(names);nm=f'{name}_{j+1}';old='P'+nm
            names.append(nm);vertices.append(u);groups[end].append(u)
            owner[old]=end;caps[end]+=1
            prefs.append(['p' if start=='H' else 'I'+start,old])
        return end,vertices
    def fork(pre,label,end):
        f=[]
        for a in ['L','R']:
            g,mid=layer(label+a+'m',2,pre)
            _,ter=layer(label+a+'t',2,g,end)
            f.append((mid,ter))
        return f
    start='H'
    for i in range(1,b):
        c=b-i
        lab=str(i)+'_';out=lab+'J'
        layerh,heads=layer(lab+'H',3,start)
        prev,X=layer(lab+'x',1,layerh)
        gates=[]
        for z in range(c+1):
            prev,L=layer(lab+'G'+str(z),3,prev,out if z==c else None)
            gates.append(L)
        prev=layerh;by=[]
        for z in range(c+2):
            prev,L=layer(lab+'B'+str(z),1,prev,out if z==c+1 else None)
            by.extend(L)
        prev,E=layer(lab+'e',1,start)
        tail=[]
        for z in range(c):
            prev,L=layer(lab+'Q'+str(z),1,prev)
            tail.extend(L)
        m=fork(prev,lab+'M',out)
        stages.append((heads,X[0],gates,by,E[0],tail,m))
        start=out
        if local:break
    final=[] if local else fork(start,'F','stop')
    n=len(names)
    names.append('dummy');prefs.append(['dummy'])
    g=[{} for _ in range(n+2)]
    for i,ps in enumerate(prefs[:-1]):
        group=owner[ps[0]]
        for u in ([n+1] if group=='H' else groups[group]):
            g[u][i]=1
    T=b+2 if local else 2+sum(c+3 for c in range(1,b))
    mod=Model(names,g,prefs,owner,caps,{})
    # The only desirable project is a previously idle one. Strict topological
    # order of the groups forces the original solution. A released group is
    # therefore a sufficient state also when multiple branches join.
    assert Counter(owner[ps[-1]] for ps in mod.prefs)==caps
    assert len({ps[-1] for ps in mod.prefs})==mod.n
    target={ps[0] for ps in mod.prefs[:-1]}
    assert not target.intersection({ps[-1] for ps in mod.prefs})
    assert all(u==mod.n or u<v for u in range(len(g)) for v in g[u])
    @cache
    def lengths(v):
        if not g[v]:return {0}
        return {n+1 for i in g[v] for n in lengths(i)}
    assert lengths(mod.n)=={T}
    return mod,T,stages,final

def first(tx,group):
    for u in group:
        if u not in tx.refused and tx.offer(u):return u
    raise AssertionError
def chain(tx,U):
    for v in U: assert tx.offer(v)
def pair(tx,two,hasmark):
    bound=2-len(tx.refused)
    if bound<=1:
        mid,ends=two[1]; first(tx,mid); first(tx,ends);return
    assert hasmark
    a,b=two;z=a[1][0]
    assert z in tx.asked
    for v in a[0]:
        if tx.offer(v):
            assert tx.offer(z);return
    first(tx,b[0]);first(tx,b[1])

def layout(b,p):
    t=optimum(b,p)-b
    u=min(b,(1+isqrt(1+8*t))//2)
    n=b-u
    assert n<=(p-1)*(t+1)
    return [list(range(i,min(i+t+1,n))) for i in range(0,n,t+1)],n

def walk(tx,b,stages,final,p):
    blocks,n=layout(b,p)
    for block in blocks:
        tx.pay({stages[i][1] for i in block})
        if tx.refused:break
    if tx.refused:
        if len(tx.refused)==1:
            i=next(k for k,s in enumerate(stages) if s[1] in tx.refused)
            tx.pay(set(stages[i][5]))
    else:
        late={final[0][1][0]}
        for h,x,gates,by,e,tail,m in stages[n:]:
            late.update([x,*tail])
        tx.pay(late)
    for h,x,gates,by,e,tail,m in stages:
        if x in tx.refused:
            if len(tx.refused)<2 and tx.offer(e):
                chain(tx,tail)
                pair(tx,m,False)
                continue
            first(tx,h);chain(tx,by)
        else:
            first(tx,h)
            if tx.offer(x):
                for group in gates:first(tx,group)
            else:
                assert len(tx.refused)==2
                chain(tx,by)
    pair(tx,final,True)

def check_cuts(b,parts):
    # Independent combinatorial check of the lower bound: if k indicators
    # appear before the last round, enumerate all ordered partitions into
    # nonempty batches, for every subset, pairing them with the last list.
    @cache
    def search(left,t):
        if not left or t<=1:return sum(b-i for i in left)
        cost=sum(b-i for i in left)
        for k in range(1,len(left)+1):
            for B in combinations(left,k):
                now=(b-1)-len(left)+k
                rest=tuple(x for x in left if x not in B)
                # lower constraints for a refusal of any indicator in batch
                charge=now-min(B)
                cost=min(cost,max(charge,search(rest,t-1)))
        return cost
    val=b+search(tuple(range(1,b)),parts)
    search.cache_clear()
    return val

def run():
    OUT.mkdir(exist_ok=True)
    data=[];bounds=[]
    for b in range(1,9):
        mod,T,steps,final=staged(b)
        if b<=3:
            (OUT/f'profile_b{b}.json').write_text(json.dumps(mod.render(),indent=2)+'\n',encoding='utf8')
        counts='-'
        if b<=2:
            counts,L=certify_instance(mod);assert L==T
        worst=[0]*b;N=0
        for k in range(3):
            for f in combinations(range(mod.n),k):
                N+=1
                for p in range(1,b+1):
                    tx=Replies(mod,set(f))
                    walk(tx,b,steps,final,p)
                    assert tx.score==T and len(tx.batches)<=p
                    worst[p-1]=max(worst[p-1],len(tx.asked))
        assert worst==[optimum(b,p) for p in range(1,b+1)],worst
        assert worst==[check_cuts(b,p) for p in range(1,b+1)]
        ex=[];local=[]
        if b<=2:
            least,_,clear,*_=build(mod.graph,2,T)
            ex=[least(mode) for mode in range(0,b+1)]
            assert ex==[b]+worst
            clear()
        if 2<=b<=4:
            one,t,_,_=staged(b,True)
            _,L=certify_instance(one)
            assert t==L
            least,_,clear,*_=build(one.graph,2,t)
            local=[least(mode) for mode in (0,1,2)]
            assert local==[b,b,b],local
            clear()
        row=[b,mod.n,T,N,counts,' '.join(map(str,worst)),' '.join(map(str,ex)) or '-',
             ' '.join(map(str,local)) or '-']
        data.append(row);print(row,flush=True)
    for b in range(1,101):
        for p in range(1,b+2):
            a=optimum(b,p)
            if p==1:assert a==b*(b+1)//2
            else:assert a==b+min(max(0,ceil((b-u)/(p-1))-1,comb(u,2)) for u in range(1,b+1))
            assert (a==b)==(p>=b)
            bounds.append([b,p,a])
    for f,names,rows in [('envelope','b n T worlds prefixes replay_B1_to_Bb exact_A_and_B local_A_B1_B2',data),
                         ('limits','b p upper',bounds)]:
        with (OUT/(f+'.csv')).open('w',newline='',encoding='utf8') as fp:
            w=csv.writer(fp);w.writerow(names.split());w.writerows(rows)
if __name__=='__main__':run()
