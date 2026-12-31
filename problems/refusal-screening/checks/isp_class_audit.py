"""Cross-check eligibility lists, trace multiplicities, equality witnesses
and the distinction between extremal pair systems and critical hypergraphs."""
import csv,itertools,collections
from math import comb
from isp_rigidity import records,families,H,OUT
from isp_rigidity_integer import check,compatible,external

def sets(G):
    # Components have disjoint labels. List every minimum witness.
    E=[set(e) for e in G]
    V=set.union(*E)
    for e in E:
        for r in range(len(V)+1):
            choices=[set(x) for x in itertools.combinations(sorted(V-e),r) if all(g==e or g.intersection(x) for g in E)]
            if choices:
                yield choices
                break

def direct(n,name):
    comp={'P3':[(0,1),(1,2)],'P4':[(0,1),(1,2),(2,3)],'K2':[(0,1)],
          'C5':[(i,(i+1)%5) for i in range(5)],
          'K3':list(itertools.combinations(range(3),2)),'K4':list(itertools.combinations(range(4),2))}
    v=0;g=[]
    for piece in name.split('+'):
        g.extend((i+v,j+v) for i,j in comp[piece])
        v=max(max(e) for e in g)+1
    cands=list(sets(g)); assert len(cands)==len(g)
    number=good=0
    for choice in itertools.product(*cands):
        number+=1
        u=v;A=[]
        for i,S in enumerate(choice):
            delta=n-2-len(S)
            assert delta>=0
            A.append(S|set(range(u,u+delta)))
            u+=delta
        assert u==H(n)
        assert all(bool(set(e)&Z)==(i!=j) for i,e in enumerate(g) for j,Z in enumerate(A))
        if all(any(set(T).isdisjoint(B) for B in A) for T in itertools.combinations(range(u),2)):
            assert len(set.union(*A))==u
            assert any(all(not set(T).isdisjoint(B) for B in A) for T in itertools.combinations(range(u),3))
            if n==4:assert len(A)==3 and all(x.isdisjoint(y) for x,y in itertools.combinations(A,2))
            good+=1
    assert bool(good)==((n==4 and name in ['K3','K2+K2+K2','P4','K2+P3']) or (n==5 and name in ['K4','C5']))
    return (n,name,v,len(g),H(n),number,good)

def run():
    seeds=[]
    for n in range(4,13):check(n,0,seeds)
    first={(n,R,*x) for n in range(4,13) for R in range(1,n) for x in records(n,R)}
    second={(*s,*x) for s in seeds for x in compatible(s)}
    assert first==second
    tracecount=0
    for rs in sorted(set(x[-1] for x in first)):
        a=sorted(tuple(4*m for m in v) for v in families(rs))
        b=sorted(external(rs))
        assert a==b
        tracecount+=len(a)
    def rows(filename):
        with (OUT/filename).open(encoding='utf8') as fp:
            return list(csv.DictReader(fp))
    keys=['degree_lists','traces','graphs_tested','labeled_hits']
    stats=collections.Counter()
    for x in rows('isp2_classes_second.csv'):
        for k in keys:stats[x['n'],x['R'],k]+=int(x[k])
    outcomes={4:{'K3'},5:{'K4'}}
    for x in rows('isp2_classes.csv'):
        for k in keys:assert int(x[k])==stats[x['n'],x['R'],k]
        if x['exceptions']:outcomes[int(x['n'])].update(x['exceptions'].split('/'))
    res=[direct(n,f) for n in outcomes for f in sorted(outcomes[n])]
    print('degree lists matched',len(first),'unique row trace checks',tracecount)
    for x in res:print(x)
    with (OUT/'isp2_exception_witnesses.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['n','first_sets','vertices','edges','ground_size','witness_choices','tau3']);w.writerows(res)

if __name__=='__main__':run()
