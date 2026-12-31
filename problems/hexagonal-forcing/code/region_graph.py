"""Recover a signed incidence tree from its labelled simple region graph.

The input promise is an area-minimal, perfectly matchable, hole-free system
with forcing independence k >= 3. Passing the checks does not prove that
an arbitrary abstract graph has a geometric realization.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import json
from estuary import ports
from side_signs import tree,stamp

ROOT=Path(__file__).resolve().parents[1]
QUERIES=(2,20,24,29,37,46,59,72)


def graph(w,L):
    edges=sorted(tuple(sorted((i,j))) for s in L for (i,_),(j,_) in combinations(s,2))
    return dict(sizes=list(w),edges=edges)


def recover(sizes,edges):
    n=len(sizes)
    q=[ports[x] for x in sizes]
    k,left=divmod(sum(q)+1-n,2)
    assert n>0 and not left and k>=3
    near=[set() for _ in range(n)]
    for i,j in edges:
        assert 0<=i<n and 0<=j<n and i!=j and j not in near[i]
        near[i].add(j)
        near[j].add(i)
    blocks=sorted({tuple(sorted({i,j}|(near[i]&near[j]))) for i,j in edges})
    assert all(2<=len(t)<=3 for t in blocks)
    assert sum(len(t)-1 for t in blocks)==n-1
    N=n+len(blocks)
    adj=[[] for _ in range(N)]
    for j,t in enumerate(blocks,n):
        for i in t:
            adj[i].append(j)
            adj[j].append(i)
    private=[x-len(adj[i]) for i,x in enumerate(q)]
    assert min(private)>=0 and sum(private)+len(blocks)==2*k
    # A single rooted traversal computes all cuts, including the parent sides.
    order=[0]
    parent={0:None}
    for i in order:
        for j in adj[i]:
            if j==parent[i]:continue
            assert j not in parent
            parent[j]=i
            order.append(j)
    assert len(order)==N
    mass=[v+2*x for v,x in zip(sizes,q)]+[0]*len(blocks)
    for v in order[:0:-1]:
        mass[parent[v]]+=mass[v]
    h=mass[0]
    assert h==(35*k-14)//4
    hist=Counter({2:sum(private)}) if sum(private) else Counter()
    shared=[]
    for j,t in enumerate(blocks,n):
        values=[2+(mass[j] if parent[j]==i else h-mass[i]) for i in t]
        odd=[stamp(m)%2 for m in values]
        assert all(2<m<h and stamp(m)<=2*((k-3)%4)+1 for m in values)
        def weight(i,r):
            if r:return 0
            return -1 if len(t)==3 and not any(odd) and sizes[i]==5 else 1
        out=[(i,weight(i,r),m) for i,r,m in zip(t,odd,values)]
        assert sum(x for i,x,m in out)==1
        shared.append(out)
        hist.update(values)
    return dict(order=k,area=h,private=private,shared=shared,
                histogram=dict(sorted(hist.items())),tests=[hist[m] for m in QUERIES])


def ledger(r):
    return sorted(sorted((i,1-x) for i,x,_ in s) for s in r['shared'])


def check_cells(A):
    b=tree(set(map(tuple,A)))
    w=list(map(len,b['regions']))
    L=[[] for _ in b['terminals']]
    for e in b['incidences']:
        L[e['terminal']].append((e['region'],1-e['weight']))
    z=[sorted(s) for s in L if len(s)>1]
    args=graph(w,z)
    v=recover(**args)
    assert ledger(v)==sorted(z) and v['histogram']==b['histogram']
    return args,v


def archive():
    from canopy_tests import orders,rows
    from estuary_examples import boards as earlier
    from canopy_examples import boards as more
    out=[]
    for k in orders:
        for i,(w,L,_,v) in enumerate(rows(k),1):
            s=graph(w,L)
            u=recover(**s)
            assert ledger(u)==sorted(sorted(g) for g in L)
            assert u['order']==k and u['histogram']==Counter(v)
            out.append(dict(order=k,index=i,graph=s,values=u['tests']))
    assert len(set(tuple(b['values']) for b in out))==len(out)
    lookup={tuple(t['values']):t for t in out}
    count=0
    for label,boards in [('estuary_examples',earlier()),('canopy_examples',more())]:
        for key,cells in boards.items():
            _,v=check_cells(cells['cells'] if isinstance(cells,dict) else cells)
            dest=lookup[tuple(v['tests'])]
            assert v['order']==dest['order'] and 'source' not in dest
            dest['source']=[label,key]
            count+=1
    for row in json.loads((ROOT/'data/books10.json').read_text('utf8'))['trees']:
        for r in row['types'].values():
            _,v=check_cells(r['cells'])
            dest=lookup[tuple(v['tests'])]
            assert v['order']==dest['order']==10 and dest['index']==row['index']
            dest['source']=['books10',row['index']]
            count+=1
    assert all('source' in u for u in out)
    for f in ('twins14','offshore','joint_gallery'):
        for r in json.loads((ROOT/'data'/(f+'.json')).read_text('utf8')):
            if r.get('k',14)<3:continue
            _,v=check_cells(r['cells'])
            assert v['order']==r.get('k',14)
            count+=1
    print(len(out),'signed trees and',count,'coordinate cross-checks')
    return dict(queries=QUERIES,entries=out)


def example(source):
    name,key=source
    v=json.loads((ROOT/'data'/(name+'.json')).read_text('utf8'))
    if name=='books10':return v['trees'][key-1]['types']['C1']['cells']
    return v[key] if name=='estuary_examples' else v[key]['cells']


def main():
    p=argparse.ArgumentParser(description=__doc__)
    options=p.add_mutually_exclusive_group()
    options.add_argument('--graph',type=Path,help='JSON with sizes and zero-based undirected edges')
    options.add_argument('--cells',type=Path,help='axial cell list or JSON record with cells')
    options.add_argument('--decode',type=int,nargs=len(QUERIES),help='eight counts in the stored order')
    options.add_argument('--example',type=int,nargs=2,metavar=('K','INDEX'),
                         help='print one optimal drawing in this class')
    options.add_argument('--write',action='store_true')
    a=p.parse_args()
    f=ROOT/'data/region_graph.json'
    if a.graph:
        print(json.dumps(recover(**json.loads(a.graph.read_text('utf8')))))
    elif a.cells:
        v=json.loads(a.cells.read_text('utf8'))
        g,t=check_cells(v['cells'] if isinstance(v,dict) else v)
        print(json.dumps(dict(graph=g,decoded=t)))
    elif a.example:
        k,i=a.example
        v=[r for r in json.loads(f.read_text('utf8'))['entries'] if (r['order'],r['index'])==(k,i)]
        if len(v)!=1:p.error('no entry for that order and index')
        print(json.dumps(example(v[0]['source'])))
    elif a.decode:
        v=[r for r in json.loads(f.read_text('utf8'))['entries'] if r['values']==a.decode]
        if len(v)!=1:p.error('no unique answer in the recoverable domain')
        print(json.dumps(v[0]))
    else:
        s=json.dumps(archive(),separators=(',',':'))+'\n'
        if a.write:f.write_text(s,encoding='utf8',newline='\n')
        assert f.read_text('utf8')==s


if __name__=='__main__':
    main()
