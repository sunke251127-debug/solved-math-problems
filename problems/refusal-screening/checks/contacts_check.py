"""Check contact compression, thresholds and the detour formulas. No external packages."""
from collections import Counter
from itertools import product,permutations,combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import csv,json,math,subprocess,sys
from contacts import audit
from layers import Layers,crossing,trees


def sample(left,right,m):
    a,b=[],[]
    for (u,v),k in m.items():
        for j in range(k):
            y=f'b{u}-{v}-{j}'
            a.append([f'a{u}',y])
            b.append([y,f'c{v}'])
    return {'left':[f'a{i}' for i in range(left)],'right':[f'c{i}' for i in range(right)],
            'middle':['unused'],'left_middle':a,'middle_right':b}


def inspect(g):
    t,C,best,N,P,z=audit(g)
    assert (t,best)==g.audit()[0:3:2]
    assert len(C)==t and all(set(C)&set(e) for e in g.routes)
    assert z['matching_calls']<=1+len(g.left)+len(g.right)+z['contacts']
    for i,x in enumerate(best):
        if math.isinf(x):
            assert not P[i] and not N[i] and all(i not in e for e in g.routes)
            continue
        W=set(N[i])
        assert P[i] in g.routes and W.intersection(P[i])=={i} and len(W)==x
        assert all(W.intersection(e) for e in g.routes)
        assert W=={next(iter(h)) for e in g.routes if len(h:=W.intersection(e))==1}
    return t,best


def direct(n,E,a,b):
    # Arc or diagonal: positive-length paths through other indices only.
    pool=set(range(n))-{a,b}
    for j in range(len(pool)+1):
        for X in combinations(pool,j):
            R={a}
            for _ in range(n):
                W={v for u,v in E if u in R and (u,v)!=(a,b) and v not in X}
                if b in W:break
                R|=W
            else:return j
    raise AssertionError


def comparison():
    count=0
    for left,right,k in ((2,2,4),(2,3,3),(3,2,3),(3,3,2),(1,4,3)):
        pairs=list(product(range(left),range(right)))
        for digits in product(range(k),repeat=len(pairs)):
            m={edge:x for edge,x in zip(pairs,digits) if x}
            g=Layers(sample(left,right,m))
            inspect(g)
            count+=1
    g=Layers(crossing(extra=7))
    t,best=inspect(g)
    assert (t,Counter(best))==(12,Counter({12:24,13:59,20:8}))
    stats=audit(g)[-1]
    assert stats=={'matching_calls':49,'contacts':48,'routes':67}
    print('Matching vs split flows and cut witnesses',count,'networks plus',stats)
    # Enlarging a parallel group moves that group's threshold, and no other one.
    h=Layers(crossing(extra=10000))
    seen=audit(h)
    assert Counter(seen[2])==Counter({12:24,13:59,10013:10001}) and seen[-1]['matching_calls']==49
    assert len({id(seen[3][i]) for i,v in enumerate(seen[2]) if v==10013})==1
    print('Large group, shared witnesses',h.n,seen[-1])
    try:audit(Layers(trees(3,3)))
    except ValueError as exc:assert 'several routes' in str(exc)
    else:raise AssertionError('accepted a nonprivate middle student')


def digraphs():
    seen=rows=0
    for n in range(1,5):
        pairs=list(permutations(range(n),2))
        scores=[0]*6
        faults=[0]*6
        for w in range(1<<len(pairs)):
            E={e for i,e in enumerate(pairs) if w>>i&1}
            D={(i,i) for i in range(n)}
            m={(a,b):1+(a*3+b+w)%4 for a,b in E|D}
            g=Layers(sample(n,n,m))
            t,_,cost,_,_,stats=audit(g)
            assert t==n and stats['matching_calls']==1+len(m)
            assert all(cost[i]==n for i in g.left+g.right)
            d={e:direct(n,E,*e) for e in m}
            for (a,b),k in m.items():
                v=n-(a==b)+k+d[a,b]
                for j in range(k):
                    assert cost[g.id[f'b{a}-{b}-{j}']]==v
                    rows+=1
            seen+=1
            for s in range(6):
                cross=sum(max(0,s-d[e]) for e in E)
                diag=sum(max(0,s+1-d[e]) for e in D)
                scores[s]=max(scores[s],2*n+diag+cross)
                faults[s]=max(faults[s],sum(max(0,s+1-d[e]) for e in E))
        print('n',n,'balanced peaks s=0..5',scores,'multigraph peaks f=0..5',faults)
        assert scores[0]==3*n and scores[1]==4*n+n*n//4
        assert faults[0]==max(2*(n-1),n*n//4)
    print('Digraph supports and middle vertices checked',seen,rows)


def cli():
    with TemporaryDirectory() as tmp:
        f=Path(tmp)/'report.csv'
        cmd=[sys.executable,'-B','-S','-X','utf8',str(Path(__file__).with_name('contacts.py')),'--csv',str(f)]
        x=subprocess.run(cmd,cwd=tmp,check=True,capture_output=True)
        assert b'pivotal 83' in x.stdout
        old=f.read_bytes()
        with f.open(encoding='utf-8-sig',newline='') as u:rows=list(csv.reader(u))
        assert len(rows)==92 and sum(x[2]=='是' for x in rows)==83
        for name,v,y,N,P in rows[1:]:
            assert len(json.loads(N))==int(v)
            assert set(json.loads(P)).intersection(json.loads(N))=={name}
        assert subprocess.run(cmd,cwd=tmp,capture_output=True).returncode!=0 and f.read_bytes()==old
        assert subprocess.run(cmd[:5]+['--budget','-1'],cwd=tmp,capture_output=True).returncode!=0


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    comparison()
    digraphs()
    cli()
    print('Contact-graph checks passed')
