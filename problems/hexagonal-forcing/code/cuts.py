"""Local test for forcing number equal to both the source and the sink count.

See notes/07 for the proof. The inputs are cell coordinates only. To test a
single system supply --cells '0:0 1:0 ...'. For unbalanced or one-block systems
the criterion is not needed. The local search enumerates assignments in one
residual region at a time, including the terminals it touches.
"""
import argparse,gzip,json
from collections import Counter
from functools import lru_cache
from types import SimpleNamespace
from chain import H,chain
from lattice import Poset,ROOT,walk,enc,dec
from state import states

def bitmask(indices):
    return sum(1<<i for i in indices)

@lru_cache(2000)
def local_states(up):
    P=SimpleNamespace(n=len(up),up=up,
        down=[{i for i,s in enumerate(up) if j in s} for j in range(len(up))])
    return tuple(states(P))

def factorize(P):
    """Tree nodes are nonnegative terminal IDs and negative region IDs."""
    T=P.terminals
    regions=range(-len(P.other),0)
    verts={i:{P.block[v] for p in P.other[-1-i] for v in walk(p)} for i in regions}
    edges={t:set() for t in T}
    for i,V in verts.items():
        edges[i]=V&T
        for t in edges[i]:edges[t].add(i)
        assert edges[i]&P.sources and edges[i]&P.sinks
        assert all(P.down[x]&V for x in V-P.sources)
        assert all(P.up[x]&V for x in V-P.sinks)
    assert sum(len(V-T) for V in verts.values())==P.n-len(T)
    assert set().union(*verts.values())==set(range(P.n))
    owner={x:i for i,V in verts.items() for x in V-T}
    for u,v in P.arc:
        if u not in T:assert v in verts[owner[u]]
        elif v not in T:assert u in verts[owner[v]]
        else:assert len(edges[u]&edges[v])==1
    root=-1
    parent={root:None};order=[root]
    for u in order:
        for v in sorted(edges[u]):
            if v==parent[u]:continue
            assert v not in parent
            parent[v]=u;order.append(v)
    assert len(order)==len(edges)
    sigma={v:(1 if v in P.sources else -1 if v in P.sinks else 0) for v in order}
    weight=sigma.copy()
    for v in reversed(order[1:]):weight[parent[v]]+=weight[v]
    assert weight[root]==0
    W={i:{t:sigma[t]*(weight[t] if parent[t]==i else -weight[i])
          for t in sorted(edges[i])} for i in regions}
    assert all(sum(W[i][t] for i in edges[t])==1 for t in T)
    assert all(sum(sigma[t]*x for t,x in w.items())==0 for w in W.values())
    return verts,edges,W

def selectors(P,V):
    ids=sorted(V)
    rev={t:i for i,t in enumerate(ids)}
    up=tuple(frozenset(rev[v] for v in P.up[t]&V) for t in ids)
    return ids,rev,local_states(up)

def lift(P,i,pattern,V,E):
    """Extend to a full assignment by constants, without using the weights."""
    x=pattern.copy()
    stack=[(i,t) for t in E[i]]
    while stack:
        u,t=stack.pop()
        for j in E[t]-{u}:
            for v in V[j]-{t}:
                assert v not in x
                x[v]=x[t]
            stack.extend((j,w) for w in E[j]-{t})
    assert len(x)==P.n and all(x[a]<=x[b] for a,b in P.arc)
    locked=set()
    for a,b in P.arc:
        if x[a]==x[b]:locked.add(b if x[a] else a)
    return dict(ones=sorted(v for v in x if x[v]),flips=sorted(set(x)-locked))

def certificate(P,check=False,details=True):
    k=len(P.sources)
    if P.n==1:return dict(special='one component',s=1,t=1,passes=True)
    if len(P.sinks)!=k:return dict(special='unbalanced',s=k,t=len(P.sinks),passes=False)
    V,E,W=factorize(P)
    results=[];total=0;trial=None
    shared={t for t in P.terminals if len(E[t])>1}
    for i in sorted(V,reverse=True):
        ids,rev,rows=selectors(P,V[i])
        J=E[i]&shared
        outside=bitmask(rev[t] for t in J)
        src=bitmask(rev[t] for t in J&P.sources)
        w=W[i]
        target=sum(w[t] for t in P.sources&E[i])
        total+=target
        def score(a,m):
            active=~(src^a)&outside
            return (m&~outside).bit_count()+sum(w[t] for t in J if active>>rev[t]&1)
        value,a=min((score(a,m),a) for a,m in rows)
        assert value<=target
        if value<target and trial is None:
            trial=lift(P,i,{t:(a>>j)&1 for j,t in enumerate(ids)},V,E)
            assert len(trial['flips'])==k-target+value<k
        if check:
            for x,m in rows:
                y=lift(P,i,{t:(x>>j)&1 for j,t in enumerate(ids)},V,E)
                assert len(y['flips'])==k-target+score(x,m)
        if details:
            C=P.other[-1-i]
            x,y,z=[sum(len(P.faces[p])==u for p in C) for u in (1,2,0)]
            q=len(w);D=4*x+6*y+2*z-7*q+10
            results.append(dict(q=q,D=D,vertices=ids,incidence=w,sources=sorted(E[i]&P.sources),
                target=target,minimum=value,shared=sorted(J),states=len(rows),
                loss=q-3+2*D-target))
    assert total==k
    return dict(s=k,t=k,passes=trial is None,regions=results,cheaper=trial)

def sharp_data(P,k,result):
    assert result['passes'] and result['s']==k and len(P.S)==H(k)
    if k<3:return ()
    assert sum(r['loss'] for r in result['regions'])==(k-3)%4
    profile=[]
    for r in result['regions']:
        q,D,x=r['q'],r['D'],r['loss']
        w=r['incidence']
        assert 0<=x<=3 and max(w.values())<=1
        assert r['minimum']==r['target']
        if q==4 and D==0:
            assert r['shared'] and all(w[t]<=0 for t in r['shared'])
        assert 2*x==sum(1-a for a in w.values())+q-6+4*D
        if x==0:
            assert (q,D)==(4,0) or (q,D)==(6,0)
            if q==6:assert set(w.values())=={1} and len(r['sources'])==3
            if q==4:assert len(r['shared'])==2 and sorted(w.values())==[0,0,1,1]
        profile.append((q,D,x))
    return tuple(sorted(profile))

def exercise():
    book={}
    for k in range(3,9):
        counts=Counter();amounts=Counter();runs=0
        for f in sorted((ROOT/'data'/'optimal').glob(f'k{k}_*.txt.gz')):
            for j,line in enumerate(gzip.decompress(f.read_bytes()).decode().splitlines()):
                if not line:continue
                P=Poset(dec(line))
                a=certificate(P,check=(j==0))
                prof=sharp_data(P,k,a)
                counts[str(prof)]+=1
                amounts.update(x for r in a['regions'] for x in r['incidence'].values())
                runs+=1
        book[f'k{k}']=dict(cases=runs,profiles=dict(sorted(counts.items())),weights=dict(sorted(amounts.items())))
        print(k,runs,'profiles',len(counts),'weights',dict(sorted(amounts.items())),flush=True)
    good=Counter()
    for k in (3,4,5,6,7,8,9,10,11,12,13,14,17,18,21,36,51,65,80,100):
        P=Poset(chain(k))
        a=certificate(P,check=(k<=14))
        sharp_data(P,k,a)
        good['chains']+=1
    book['chain7']=certificate(Poset(chain(7)))
    return book,good

def contrast(exe,book,good):
    """Test the same condition on successes and failures, including stars."""
    from regenerate import paths,stars
    from itertools import islice
    from verifycat import evaluate
    assert next(stars((6,6,6)),None) is None
    for name,seq in [('5-6',paths((5,6))),('F-6-6',paths((0,6,6))),
            ('6-2-6',paths((6,2,6))),('star',stars()),('star200',stars((2,0,0)))]:
        batch=list(islice(seq,120))
        assert len(batch)==120
        results=list(evaluate(exe,(''.join(enc(S)+'\n' for S in batch)).encode()))
        assert len(batch)==len(results)
        for j,(S,w) in enumerate(zip(batch,results)):
            P=Poset(S)
            a=certificate(P,check=(j<8))
            s,t,f=w[4:7]
            assert s==a['s'] and t==a['t'] and (s==t==f)==a['passes']
            if s!=t:good['unbalanced']+=1
            elif a['passes']:good['tight']+=1
            else:
                good['strict']+=1
                if 'failure' not in book and name=='F-6-6':
                    book['failure']=dict(cells=enc(S),global_forcing=f,local=a)
                assert f<=len(a['cheaper']['flips'])<s
    assert good['strict']>0 and good['tight']>0
    book['other']=dict(sorted(good.items()))
    print('Additional tests',book['other'],flush=True)

if __name__=='__main__':
    from pathlib import Path
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cells')
    p.add_argument('--exe',type=Path)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    if args.cells:
        print(json.dumps(certificate(Poset(dec(args.cells))),indent=2))
    else:
        if not args.exe:p.error('Use --exe path/to/graphcheck or --cells.')
        book,good=exercise()
        contrast(args.exe,book,good)
        text=json.dumps(book,indent=2)+'\n'
        file=ROOT/'data'/'cuts.json'
        if args.write:file.write_text(text,encoding='utf-8')
        else:assert file.read_text(encoding='utf-8')==text
