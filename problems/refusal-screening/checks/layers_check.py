"""Independent checks for 'Pivotal vertices in three-layer networks'.

No data files, third-party packages or randomness required. Python >=3.10.
"""
from collections import Counter
from itertools import combinations, product, permutations
from math import inf
import subprocess,sys,csv,json,tempfile
from pathlib import Path
from layers import Layers,crossing,trees


def subsets(items):
    items=tuple(items)
    for k in range(len(items)+1):
        yield from combinations(items,k)


def extremes(t,s):
    return max(t*(1+(s+3)**2//4),(s+3)*t+s*(t*t//4))


def small(a,b,c):
    """Enumerate cuts directly without split networks, path packing or flow."""
    A,B,C=range(a),range(a,a+b),range(a+b,a+b+c)
    vertices=tuple(range(a+b+c))
    names=['u'+str(x) for x in vertices]
    def edges(block):return [[names[x],names[y]] for x,y in block]
    acuts=list(map(frozenset,subsets(vertices)))
    count=nonempty=critical=0
    for left,right in product(subsets(product(A,B)),subsets(product(B,C))):
        arcs=set(left+right)
        routes=[{x,y,z} for x,y,z in product(A,B,C) if (x,y) in arcs and (y,z) in arcs]
        fam=[]
        for X in acuts:
            if all(X&e for e in routes) and not any(M<=X for M in fam):fam.append(X)
        t=min(map(len,fam))
        profile=[min((len(M) for M in fam if i in M),default=inf) for i in vertices]
        g=Layers({'left':[names[u] for u in A],'middle':[names[u] for u in B],
                  'right':[names[u] for u in C],'left_middle':edges(left),'middle_right':edges(right)})
        assert g.names==names
        assert sorted(map(sorted,routes))==sorted(map(list,g.routes))
        t0,T,best,N,path=g.audit()
        assert t==t0 and len(T)==t and frozenset(T) in fam
        assert profile==best
        for u,x in enumerate(profile):
            if x==inf:assert not N[u] and not path[u]
            else:
                assert frozenset(N[u]) in fam and x==len(N[u])
                assert set(path[u]) in routes and set(path[u])&set(N[u])=={u}
        assert sum(x<=t for x in profile)<=3*t
        assert sum(x<=t+1 for x in profile)<=extremes(t,1)
        for s in range(2,len(vertices)-t+1):
            bound=3*t+t*((s+2)**2//4)+2*s*t+s*t*t/4+s*(s-1)*t/4+2*s*s*t
            assert sum(x<=t+s for x in profile)<=bound
        count+=1
        nonempty+=bool(t)
        critical+=sum(x==t+1 for x in profile)
    print('Layer sizes',a,b,c,'networks',count,'with routes',nonempty,'first pivotal at t+1',critical)


def clauses(n):
    """Check the counting lemma on all unary exclusions and directed pairs."""
    states=list(product('LBR',repeat=n))
    allbits=(1<<len(states))-1
    bits={(i,x):sum(1<<k for k,z in enumerate(states) if z[i]==x)
          for i,x in product(range(n),'LBR')}
    # Store the sets of assignments excluded by each possible clause.
    forbidden=list(bits.values())+[allbits^(bits[i,'L']|bits[j,'R'])
                                     for i,j in permutations(range(n),2)]
    bound=max(2*n+q*q//4-q for q in range(n+1))
    num=largest=0
    for conds in subsets(forbidden):
        seen=twice=0
        for D in conds:
            twice|=seen&D
            seen|=D
        if seen==allbits or any(not (D&~twice) for D in conds):continue
        num+=1
        largest=max(largest,len(conds))
    assert largest==bound
    print('Irredundant systems',n,'variables',num,'maximum',largest)


def digraphs(n):
    """Delete each arc in turn, enumerate all internal blockers."""
    V=range(n)
    def cost(G,start,end):
        for rm in subsets(sorted(set(V)-{start,end})):
            R={start}
            for _ in V:
                R|={y for x,y in G if x in R and y not in rm and (x,y)!=(start,end)}
            if end not in R:return len(rm)
        raise AssertionError('Simple graph')
    count=0
    for E in subsets(permutations(V,2)):
        b=[cost(E,x,y) for x,y in E]
        if b and not max(b):
            assert len(E)<=max(2*(n-q)+q*q//4 for q in range(1,n+1))
        for s in range(1,5):
            if all(c<s for c in b):
                W=sum(s-c for c in b)
                assert 4*W<=s*n*n+s*(s-1)*n+8*s*s*n
        count+=1
    print('Digraphs with alternative-path costs',n,'vertices',count)


def examples():
    cases=0
    for t,s in product(range(1,10),range(1,5)):
        for source,expected in [(trees,t*(1+(s+3)**2//4)),
                                 (crossing,(s+3)*t+s*(t*t//4))]:
            g=Layers(source(t,s))
            k,_,p,_,_=g.audit()
            assert k==t and g.n==expected and max(p)==t+s
            if source is crossing:
                assert Counter(p)=={t:2*t,t+s:expected-2*t}
            cases+=1
    g=Layers(crossing())
    assert g.audit()[0]==12 and Counter(g.audit()[2])=={12:24,13:60}
    g=Layers(crossing(extra=7))
    t,_,profile,_,_=g.audit()
    assert (g.n,len(g.routes),t)==(91,67,12)
    assert Counter(profile)=={12:24,13:59,20:8}
    print('Constructions',cases,'plus both examples. Thresholds',sorted(Counter(profile).items()))


def interface():
    with tempfile.TemporaryDirectory() as scratch:
        p=Path(scratch)/'cuts.csv'
        j=p.with_suffix('.json')
        j.write_text(json.dumps(crossing(extra=7)),'utf8')
        args=[sys.executable,'-B','-X','utf8',str(Path(__file__).with_name('layers.py')),str(j),
              '--csv',str(p),'--budget','13']
        out=subprocess.run(args,text=True,encoding='utf8',capture_output=True,check=True)
        assert 'Budget 13 pivotal 83' in out.stdout
        data=p.read_bytes()
        with p.open('r',encoding='utf-8-sig',newline='') as f:
            rows=list(csv.reader(f))[1:]
        assert len(rows)==91 and sum(row[2]=='是' for row in rows)==83
        for name,k,_,N,route in rows:
            assert len(json.loads(N))==int(k)
            assert set(json.loads(N))&set(json.loads(route))=={name}
        assert subprocess.run(args,capture_output=True).returncode and p.read_bytes()==data
    for bad in [{},{'left_middle':[['u','v']],'middle_right':[['v','u']]},
                {'left_middle':[[]],'middle_right':[]},{'left_middle':[],'middle_right':[[0,'u']]}]:
        try:Layers(bad)
        except ValueError:continue
        raise AssertionError('Bad input accepted')
    print('CLI, CSV witnesses, overwrite protection and invalid-input checks passed')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for dims in [(2,2,2),(2,3,2),(3,2,2),(2,2,3)]:small(*dims)
    for n in (1,2,3):clauses(n)
    digraphs(4)
    examples()
    interface()
    print('Three-layer checks passed')
