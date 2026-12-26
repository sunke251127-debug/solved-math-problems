"""Independent zero-defect catalogue using the exterior corners (rim.cpp).
Compile g++ -std=c++17 -O3 code/rim.cpp -o rim, run python code/rimcheck.py --exe ./rim.
For each candidate graph, solve using NetworkX matching, followed by independent
vertex-level include/propagate and explicit competing-set certificates.
"""
from independent import *
import subprocess
from lattice import canon,dec,enc,valid,step,near,walk
import os

def parse(raw):
    z,N,pts=raw.decode('ascii').strip().split(';')
    S=dec(N)
    assert len(S)==int(z)
    A=[tuple(map(int,v.split(':'))) for v in pts.split()]
    q=(2*int(z)+10)//3
    assert 3*q==len(A)==len(set(A)) and not (S & set(A))
    W=S|set(A)
    for p,u,v in zip(A[::3],A[1::3],A[2::3]):
        assert v in near(u) and {u,v}<=near(p)
        assert near(u)&W=={p,v} and near(v)&W=={p,u}
        allowed=next({step(p,i+3),step(p,i+4)} for i in range(6)
                     if {step(p,i),step(p,i+1)}=={u,v})
        if not (near(p)&W)<=(allowed|{u,v}):return q,None
    assert valid(W)
    return q,canon(W)

def solve(S,full):
    g=graph(set(S))
    A={v for v in g if v[1]%3==1}
    if 2*len(A)!=len(g):return None
    m=nx.bipartite.maximum_matching(nx.Graph(g),top_nodes=A)
    if len(m)!=len(g):
        # Find an explicit Hall-deficient set.
        bad=A-set(m)
        while True:
            N=set().union(*(g[v] for v in bad))
            assert N<=m.keys()
            new={m[v] for v in N}-bad
            if not new:break
            bad|=new
        assert len(N)<len(bad)
        return None
    if not full:return True
    vs,nb=encode_graph(S)
    idmap={v:i for i,v in enumerate(vs)}
    rows=all_maximal_size(nb,[idmap[m[v]] for v in vs])
    return audit(rows,nb,make_cert(rows,len(vs)))

def check_book(q,got):
    path=ROOT/'data'/f'regions{q}.json'
    if not path.exists():return False
    old=json.loads(path.read_text(encoding='utf8'))['list']
    old={canon(dec(i['shape'])):{int(a):b for a,b in i['dist'].items()} for i in old}
    assert set(old)==set(got)
    for s,w in got.items():
        if w is not True:assert old[s]==w
    return True

def main():
    p=argparse.ArgumentParser(description=__doc__)
    inp=p.add_mutually_exclusive_group(required=True)
    inp.add_argument('--exe',type=Path)
    inp.add_argument('--input',type=Path)
    p.add_argument('--q',type=int,default=12,choices=[4,6,8,10,12])
    p.add_argument('--full-through',type=int,default=12,help='compute a direct force certificate up through this many terminals')
    p.add_argument('--write',action='store_true')
    p.add_argument('--require-books',action='store_true')
    args=p.parse_args()
    if args.exe:
        data=subprocess.check_output([str(args.exe.resolve()),str((3*args.q-10)//2)])
    else:data=args.input.read_bytes()
    candidates=defaultdict(set); counts=Counter()
    for raw in data.splitlines():
        q,key=parse(raw)
        if q>args.q:continue
        counts[q]+=1
        if key is not None:candidates[q].add(key)
    for q in range(4,args.q+1,2):
        print('q =',q,'proposals',counts[q],'distinct',len(candidates[q]),flush=True)
        results={}
        for w in sorted(candidates[q]):
            h=solve(w,q<=args.full_through)
            if h is not None:results[w]=h
        ok=check_book(q,results)
        if args.require_books:assert ok
        print('matched',len(results),'f counts',dict(sorted(Counter(min(h) for h in results.values() if h is not True).items())),
              'book',('PASS' if ok else 'pending'),flush=True)
        if q>args.full_through:continue
        out=ROOT/'data'/f'rim{q}.json.gz'
        packed=json.dumps({enc(s):h for s,h in results.items()},separators=(',',':')).encode()
        if args.write:out.write_bytes(gzip.compress(packed,mtime=0))
        else:assert gzip.decompress(out.read_bytes())==packed
        print('vertex witnesses PASS |',out.name,flush=True)
if __name__=='__main__':main()
