"""A second geometric assembly, independent of splice.py / catalogue.py.
The input consists only of short shapes and the alternate rim catalogue.
No colour or flip-cost pruning is performed when placing pieces.
Regenerate every path and star of the needed sizes, solve the whole graphs,
then compare the filtered lists as exact sets of geometric orbits.
"""
from lattice import *
from verifycat import evaluate
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
import argparse,gzip,json
import networkx as nx

D0=frozenset(((0,1),(1,0)))
O=(0,0)
def surround(S):return set().union(*(near(v) for v in S))-S

@lru_cache(None)
def catalog(label):
    q=4 if label==0 else label
    if label in (2,4,5,7):
        a=json.loads((ROOT/'data'/'short.json').read_text())
        return [dec(y['shape']) for y in a[str(label)]['list']]
    return [dec(y) for y in json.loads(gzip.decompress((ROOT/'data'/f'rim{q}.json.gz').read_bytes()))]

def mirrors(S):
    for _ in range(6):
        yield S
        yield frozenset((y,x) for x,y in S)
        S=frozenset((x+y,-x) for x,y in S)

def shift(S,p):
    return frozenset((x+p[0],y+p[1]) for x,y in S)

def mounts(S):
    # Every pair of cells forming an external triangle on a single contact.
    # Extra apparent triangles are tested for an exact two-neighbour condition.
    for p in sorted(S):
        for a,b in combinations(sorted(S&near(p)),2):
            if near(a)&S=={p,b} and near(b)&S=={p,a}:
                yield p,frozenset((a,b))

@lru_cache(None)
def leaf(label):
    normalized=set()
    for S in catalog(label):
        assert len(list(mounts(S)))==(label or 4)
        for R in mirrors(S):
            for (x,y),A in mounts(R):
                if shift(A,(-x,-y))==D0:
                    normalized.add(shift(R-A,(-x,-y)))
    return normalized

@lru_cache(None)
def at(label,p,A):
    # Choose a rotation by trying the six bases. Reflections of the leaf
    # already occur in the parent-independent list.
    k=next(i for i in range(6) if {step(p,i),step(p,i+1)}==A)
    out=[]
    for R in leaf(label):
        for _ in range(k):R=frozenset((-y,x+y) for x,y in R)
        out.append(shift(R,p))
    return out

def polyhexes(n):
    A={frozenset((O,))}
    for _ in range(1,n):
        B=set()
        for S in A:
            for v in surround(S):
                a=min(S|{v})
                B.add(shift(S|{v},(-a[0],-a[1])))
        A=B
    return A

def elementary(T):
    # Check alternating cycles through matching edges using a fresh matching.
    g=nx.Graph(adjacency(T))
    if len(g)%2 or not valid(T):return False
    U={v for v in g if black(v)}
    m=nx.bipartite.maximum_matching(g,top_nodes=U)
    if len(m)!=len(g):return False
    dig=nx.DiGraph()
    for x in U:
        dig.add_edges_from((x,m[y]) for y in g[x])
    return nx.is_strongly_connected(dig)

@lru_cache(None)
def templates(t):
    options=[]
    for T in polyhexes(2*t):
        if not elementary(T):continue
        g=adjacency(T)
        ports=defaultdict(list)
        for p in surround(T):
            A=near(p)&T
            if len(A)!=2:continue
            a,b=A
            if a not in near(b):continue
            y=set(walk(p))&(set(walk(a))^set(walk(b)))
            if len(y)==2 and all(len(g[v])==2 for v in y):
                ports[black(next(iter(y)))].append(p)
        for P in ports.values():
            for J in combinations(sorted(P),t):
                if any(y in near(x) for x,y in combinations(J,2)):continue
                options.append((T,J))
    return options

def anchored(p,A,t):
    for T,J in templates(t):
        for u in J:
            offset=(p[0]-u[0],p[1]-u[1])
            R=shift(T,offset)
            if R&near(p)==A:
                yield R,sorted(shift(J,offset)-{p})

@lru_cache(None)
def attached(label,p,A):
    out=set()
    for T,(q,) in anchored(p,A,2):
        rim=surround(T)-{q}
        for tail in at(label,q,frozenset(T&near(q))):
            if tail.isdisjoint(T) and tail.isdisjoint(rim):
                ext=tail|(T-A)
                out.add(ext)
    return [(r,r|surround(r)) for r in out]

def choices(X,x,label):
    p,A=x
    return [(Y,B) for Y,B in attached(label,p,A) if B.isdisjoint(X-A)]

def paths(labels):
    a,b,*c=labels
    for X in catalog(a):
        for L in permutations(mounts(X),1+len(c)):
            U=choices(X,L[0],b)
            if c:
                W=choices(X,L[1],c[0])
                for Y,avoid in U:
                    for Z,_ in W:
                        if Z.isdisjoint(avoid):yield X|Y|Z
            else:
                for Y,_ in U:yield X|Y
    attached.cache_clear();at.cache_clear()

def stars(labels=(2,6,6)):
    assert len(labels)==3 and labels[1]==labels[2]
    for T,J in templates(3):
        rim=surround(T)
        def limbs(label,p):
            for A in at(label,p,frozenset(near(p)&T)):
                if A.isdisjoint(T) and A&rim=={p}:
                    yield A,A|surround(A)
        for p in J:
            q,r=sorted(set(J)-{p})
            W=list(limbs(labels[2],r))
            for A,F in limbs(labels[0],p):
                for B,G in limbs(labels[1],q):
                    if B.isdisjoint(F):
                        for C,_ in W:
                            if C.isdisjoint(F) and C.isdisjoint(G):yield T|A|B|C
    at.cache_clear()

def shorten(S):
    # Encode sorted normalised coordinates as successive pairs of unsigned bytes.
    return bytes(i for a,b in canon(S) for i in (a+1,b+80))
def decode(b):return frozenset((x-1,y-80) for x,y in zip(b[::2],b[1::2]))

def second(k,exe,emit):
    families={
        5:[[(5,6)],[(0,2,6)]],
        6:[[(0,2,8)],[(0,4,6)],[(0,5,5)],[(5,8)],[(6,7)],[(2,6,6),(6,2,6),'star']],
        7:[[(0,6,6)]],
        8:[[(0,6,8)],[(6,6,6),'star']]}
    report={}
    for cases in families[k]:
        name='k'+str(k)+'_'+'-'.join(str(a) if a else 'F' for a in cases[0])+'.txt.gz'
        desired={shorten(dec(x)) for x in gzip.decompress((ROOT/'data'/'optimal'/name).read_bytes()).decode().splitlines() if x}
        raw=set()
        for pat in cases:
            gen=stars(cases[0]) if pat=='star' else paths(pat)
            for S in gen:raw.add(shorten(S))
            print('assembled',pat,len(raw),flush=True)
        ordered=sorted(raw)
        txt=''.join(enc(decode(v))+'\n' for v in ordered).encode('ascii')
        got=list(evaluate(exe,txt))
        assert len(got)==len(ordered)
        hist=Counter(x[6] for x in got)
        ok={v for v,w in zip(ordered,got) if w[6]==k}
        assert not any(f>k for f in hist) and ok==desired,(name,len(ok),len(desired),len(ok-desired),len(desired-ok))
        print(name,'PASSED',len(desired),dict(sorted(hist.items())),flush=True)
        report[name]=dict(sorted(hist.items()))
    dest=ROOT/'data'/'optimal'/f'cross{k}.json'
    content=json.dumps(report,indent=2)+'\n'
    if emit:dest.write_text(content,encoding='utf8')
    else:assert dest.read_text(encoding='utf8')==content

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--exe',type=Path,required=True)
    ap.add_argument('--k',type=int,nargs='+',default=[5,6,7,8])
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    for t in (2,3):
        print(2*t,'cells',len(templates(t)),'templates modulo translation',len(list(anchored(O,D0,t))),'at specified mark',flush=True)
    for k in args.k:second(k,args.exe,args.write)
