"""Independent certificate for the 57-face example.
No implication graph, no contraction and no poset theorem are used to certify f.
Every maximum set is a binary row on the original vertex set, not on SCCs.
The only automated grouping is by equality/complement of observed membership
columns. For each maximum set the certificate supplies actual disjoint rivals
and an identifying subset with the same cardinality. Auditing the resulting
rows does not require trusting the method used to find them.
"""
import argparse
from collections import Counter,defaultdict
from pathlib import Path
import gzip, hashlib, json, sys
from itertools import combinations
from chain import chain, H
from lattice import ROOT
sys.path.insert(0,str(ROOT/'previous'))
from hexagons import graph

def bits(m):
    while m:
        t=m & (-m)
        yield t.bit_length()-1
        m-=t

def encode_graph(S):
    g=graph(S)
    vertices=sorted(g); idx={v:i for i,v in enumerate(vertices)}
    nb=[sum(1<<idx[w] for w in g[v]) for v in vertices]
    return vertices,nb

def find_mate(nb):
    # Only the original certificate generator uses this optional package.
    import networkx as nx
    G=nx.Graph()
    G.add_nodes_from(range(len(nb)))
    G.add_edges_from((v,w) for v,N in enumerate(nb) for w in bits(N))
    M=nx.algorithms.bipartite.maximum_matching(G,top_nodes=None)
    return [M[i] for i in range(len(nb))]

def all_maximal_size(nb,mate):
    """Direct binary search. Choose one endpoint per matching edge.
    A rejected endpoint's mate must be in. Propagation only deletes impossible choices.
    """
    n=len(nb);allnodes=(1<<n)-1
    assert sorted(mate)==list(range(n)) and n%2==0
    assert all(mate[mate[i]]==i and nb[i]>>mate[i]&1 for i in range(n))
    edges=[(1<<i,1<<mate[i]) for i in range(n) if i<mate[i]]
    edges.sort(key=lambda e: -sum(nb[v].bit_count() for v in bits(e[0]|e[1])))
    forces=[sum(1<<mate[j] for j in bits(mask)) for mask in nb]
    def branch(I,no,todo):
        while todo:
            b=todo & -todo
            todo^=b
            if I&b:continue
            if no&b:return
            i=b.bit_length()-1
            I|=b
            no|=nb[i]
            todo|=forces[i]&~I
        if I|no==allnodes:
            assert I.bit_count()==n//2
            yield I
        else:
            u,v=next(e for e in edges if not ((e[0]|e[1])&(I|no)))
            yield from branch(I,no,u)
            yield from branch(I,no,v)
    result=sorted(branch(0,0,0))
    assert result and len(result)==len(set(result))
    return result

def transpose(rows,n):
    # columns[v] is the exact bitset of solutions containing vertex v.
    columns=[bytearray((len(rows)+7)//8) for _ in range(n)]
    for j,I in enumerate(rows):
        b=1<<(j%8)
        for v in bits(I):columns[v][j//8]|=b
    return [int.from_bytes(x,'little') for x in columns]

def make_cert(rows,n):
    cols=transpose(rows,n)
    flip=defaultdict(int)
    all_ids=(1<<len(rows))-1
    for v,c in enumerate(cols):flip[min(c,all_ids^c)]|=1<<v
    ids={I:j for j,I in enumerate(rows)}
    cert=[]
    for j,I in enumerate(rows):
        rivals=[];pins=[]
        for F in flip.values():
            if I^F in ids:
                rivals.append(ids[I^F])
                pins.append(next(bits(I&F)))
        cert.append((sorted(pins),sorted(rivals)))
    return cert

def audit(rows,nb,cert):
    n=len(nb)
    assert len(rows)==len(cert)
    cols=transpose(rows,n)
    all_ids=(1<<len(rows))-1
    hist=Counter()
    for j,(I,(pins,rivals)) in enumerate(zip(rows,cert)):
        assert len(pins)==len(rivals)
        assert I.bit_count()==n//2 and all(not (I&nb[v]) for v in bits(I))
        remains=all_ids
        for x in pins:
            assert 0<=x<n and I>>x&1
            remains &= cols[x]
        assert remains==1<<j  # actual forcing subset of this maximum set
        used=0
        for r in rivals:
            assert 0<=r<len(rows)
            miss=I&~rows[r]
            assert miss and not (miss&used) # every such difference needs a distinct pin
            used|=miss
        hist[len(pins)]+=1
    return dict(sorted(hist.items()))

def run(k,write):
    S=chain(k)
    verts,nb=encode_graph(S)
    path=ROOT/'data'/f'certificate{k}.json.gz'
    if write:
        mate=find_mate(nb)
        rows=all_maximal_size(nb,mate)
        cert=make_cert(rows,len(nb))
        d={'k':k,'cells':sorted(S),'vertices':verts,'mate':mate,
           'rows_hex':[format(I,'x') for I in rows],'pins_and_rivals':cert}
    else:
        d=json.loads(gzip.decompress(path.read_bytes()))
        assert d['k']==k and list(map(tuple,d['vertices']))==verts and set(map(tuple,d['cells']))==S
        rows=all_maximal_size(nb,d['mate'])
        assert d['rows_hex']==[format(I,'x') for I in rows]
        cert=d['pins_and_rivals']
    hist=audit(rows,nb,cert)
    assert min(hist)==k and len(S)==H(k)
    if write:
        data=json.dumps(d,separators=(',',':')).encode()
        path.write_bytes(gzip.compress(data,compresslevel=9,mtime=0))
    print('cells',len(S),'vertices',len(nb),'maximum',len(nb)//2,'sets',len(rows),'forcing counts',hist,flush=True)
    print(path.name,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    return hist

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    p.add_argument('--k',type=int,nargs='+',default=list(range(2,8)))
    opts=p.parse_args()
    for k in opts.k:run(k,opts.write)
