"""A second four-core enumeration for the exact 22-face minimum.
Any connected four-set containing the origin lies in its radius-three ball.
Check every such set independently (trees are not assumed).
Determine the possible two terminal cells after choosing all six contacts.
Compare two independent-set solvers on each of the resulting five shapes.
"""
from itertools import combinations,product
from lattice import *
import sys, json
sys.path.insert(0,str(ROOT/'previous'))
from check_cases import canonical, optima, graph
from independent import encode_graph, find_mate, all_maximal_size, make_cert, audit

def from_scratch():
    ball={ (x,y) for x in range(-3,4) for y in range(-3,4) if -3<=x+y<=3 }
    centers={canonical({(0,0),*c}) for c in combinations(ball-{(0,0)},3)
             if len(components({(0,0),*c}))==1}
    print('All connected four-cell cores up to symmetry:',len(centers),flush=True)
    found=set();tried=0
    for T in centers:
        R=set(T)
        N=sorted(set().union(*map(near,R))-R)
        for L in combinations(N,6):
            tried+=1
            comp=R.union(L)
            options=[]
            for p in L:
                others={i for i in range(6) if step(p,i) in comp}
                allowed=[{step(p,i+3),step(p,i+4)} for i in range(6)
                         if others<={i,(i+1)%6}]
                if not allowed:break
                options.append(allowed)
            if len(options)<6:continue
            for A in product(*options):
                S=comp.union(*A)
                if len(S)!=22:continue
                if any((near(u)&S) - (a|{p}) for p,a in zip(L,A) for u in a):continue
                if valid(S):found.add(canonical(S))
    print('Choices of six positions:',tried,'surviving shapes:',len(found),flush=True)
    return found

def main():
    raw=from_scratch()
    assert len(raw)==10
    import networkx as nx
    exam=set()
    for a in sorted(raw):
        g=graph(set(a));H=nx.Graph(g)
        left={v for v in g if v[1]%3==1}
        M=nx.bipartite.maximum_matching(H,top_nodes=left)
        if len(M)==len(g):
            exam.add(a)
        else:
            X=left if left-M.keys() else g.keys()-left
            bad=set(X-M.keys())
            while True:
                neigh=set().union(*(g[v] for v in bad))
                assert neigh<=M.keys()
                out={M[v] for v in neigh}-bad
                if not out:break
                bad.update(out)
            assert len(neigh)<len(bad)
            print('Hall deficit',len(bad),len(neigh),'in',len(g),'vertices')
    print('With perfect matching:',len(exam))
    book=json.loads((ROOT/'data'/'regions6.json').read_text(encoding='utf8'))['list']
    assert {canonical(dec(x['shape'])) for x in book}==exam
    for i,item in enumerate(book):
        S=dec(item['shape'])
        g=adjacency(S)
        fam=optima(g)
        vs,nb=encode_graph(S)
        rows=all_maximal_size(nb,find_mate(nb))
        assert fam=={frozenset(x for j,x in enumerate(vs) if m>>j&1) for m in rows}
        hist=audit(rows,nb,make_cert(rows,len(vs)))
        assert hist=={int(j):b for j,b in item['dist'].items()}
        print(i+1,len(vs),len(fam),hist,flush=True)
    assert len(exam)==5 and sum(x['k']==3 for x in book)==4
if __name__=='__main__':main()
