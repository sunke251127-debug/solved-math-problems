"""Construct weighted DAGs for targets 5 and 8 from induced matchings.
The base construction uses points x+y,x-y modulo an integer, requiring uniqueness of midpoints. For tests
with two colors and tiny graphs we also allow arbitrary induced matchings.
No external packages. Every named vertex is one shared status bit.
"""
from itertools import combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
from math import prod

def check(M,n):
    q=len(M[0]);assert q>0 and len(M)==n
    E=set()
    for P in M:
        assert len({i for i,j in P})==len({j for i,j in P})==len(P)==q
        for i,j in P:
            assert (i,j) not in E and 0<=i<n and 0<=j<n
            E.add((i,j))
    for P in M:
        U,V=zip(*P)
        assert E.intersection(product(U,V))==set(P)
    return M

def modular(b,S):
    assert b>=1 and len(set(S))==len(S)
    assert all(x==y==z or (x+y-2*z)%b for x,y,z in product(S,repeat=3))
    return check([[((k+t)%b,(k-t)%b) for t in S] for k in range(b)],b)

def tensor(M,h):
    b=len(M)
    words=list(product(range(b),repeat=h))
    lookup={w:i for i,w in enumerate(words)}
    def make(w):
        for row in product(*(M[k] for k in w)):
            x,y=zip(*row)
            yield lookup[x],lookup[y]
    return check([list(make(w)) for w in words],len(words)),words

def groups(x):return [part for part in x if part]

class DAG:
    def __init__(self,T):
        self.T=T; self.g={'s':{}}; self.entry={}
        self.pools=defaultdict(list)
        self.add_idle={}
        self.ordinary=[]
        self.selections=[]
    def vertex(self,v,entry=None,pool=None):
        assert v not in self.g
        self.g[v]={}
        if entry is not None:
            self.g['s'][v]=entry
            self.entry[v]=entry
        self.pools[pool if pool is not None else ('unit',v)].append(v)
    def arc(self,u,v,w):
        assert w>=1 and v in self.g and v not in self.g[u]
        self.g[u][v]=w
        self.ordinary.append((u,v,w))
    def group(self,pool,destination,w):
        assert pool not in self.add_idle and self.pools[pool]
        self.add_idle[pool]=(destination,w)
        for u in self.pools[pool]:
            assert destination not in self.g[u]
            self.g[u][destination]=w
    def forbid(self,u,v):
        assert u in self.entry and v in self.entry
        self.selections.append((u,v))
    def clique(self,S):
        for u,v in combinations(S,2):self.forbid(u,v)
    def finish(self):
        ranks=Counter()
        for u,v,w in self.ordinary:ranks[v]=max(ranks[v],w)
        for v,w in self.add_idle.values():ranks[v]=max(ranks[v],w)
        for u,v in self.selections:
            ranks[v]=max(self.T-1,ranks[v]+1)
            self.arc(u,v,ranks[v])
        deg=Counter(v for row in self.g.values() for v in row)
        self.order=['s']
        for a in self.order:
            for b in self.g[a]:
                deg[b]-=1
                if deg[b]==0:self.order.append(b)
        assert len(self.order)==len(self.g)
    def longest(self,F):
        gain={}
        for u in reversed(self.order):
            if u not in F:gain[u]=max([0]+[w+gain[v] for v,w in self.g[u].items() if v in gain])
        return gain['s']
    def certificates(self):
        out=set()
        def visit(u,P,value):
            if value>=self.T:out.add(P);return
            for v,w in self.g[u].items():visit(v,P|{v},value+w)
        visit('s',frozenset(),0)
        return out

    def ranked(self):
        """Realize every arc with a strict rank. The only padding consists of
        occupied projects in immobile groups. Return a complete ranked system.
        """
        old={v:('P',v) for v in self.g if v!='s'}
        own={v:key for key,P in self.pools.items() for v in P}
        cap={k:len(v) for k,v in self.pools.items()}
        groups={old[v]:own[v] for v in own}
        old['anchor']='fixed';own['anchor']='expand';cap['expand']=1
        groups.update({'fixed':'expand','p':'expand'})
        prefs=defaultdict(dict)
        def add(v,obj,w):
            assert w not in prefs[v],(v,w,prefs[v])
            prefs[v][w]=obj
        for v,w in self.entry.items():add(v,'p',w)
        for u,v,w in self.ordinary:add(v,old[u],w)
        for key,(v,w) in self.add_idle.items():
            groups['vacant',key]=key
            add(v,('vacant',key),w)
        wishes={}
        pads=set()
        for v in old:
            order=[]
            for k in range(max(prefs[v],default=0),0,-1):
                if k not in prefs[v]:pads.add(k)
                order.append(prefs[v].get(k,('blocked',k)))
            order.append(old[v])
            wishes[v]=tuple(order)
            assert len(order)==len(set(order))
        for k in pads:
            a=('pad',k);p=('blocked',k)
            old[a]=p;own[a]=('dummy',k);cap[own[a]]=1
            groups[p]=own[a];wishes[a]=(p,)
        return (old,own,cap,groups,wishes)

def reconstruct(system):
    old,own,cap,pgroup,wishes=system
    held={p:v for v,p in old.items()}
    assert len(held)==len(old)==len(wishes)
    assert Counter(own.values())==cap
    idle=defaultdict(set)
    bygroup=defaultdict(set)
    for p,k in pgroup.items():
        if p not in held:idle[k].add(p)
    graph={v:{} for v in list(old)+['s']}
    bygroup['expand'].add('s')
    for v,k in own.items():
        assert pgroup[old[v]]==k
        bygroup[k].add(v)
    for v,ranking in wishes.items():
        assert ranking[-1]==old[v]
        for w,p in enumerate(reversed(ranking[0:-1]),1):
            pred=[held[p]] if p in held else bygroup[pgroup[p]]
            for u in pred:
                if u=='anchor' or (isinstance(u,tuple) and u[0]=='pad'):continue
                graph[u][v]=max(graph[u].get(v,0),w)
    return {v:edges for v,edges in graph.items() if v!='anchor' and v[:1]!=('pad',)}

class Selector:
    """Left and right use identical combinatorics. The exceptional endpoint is
    V on the left and U on the right. At optimum exactly one selector survives
    per copy, the extra index designates a protected edge and a color is live."""
    def __init__(self,G,base,h,side):
        left=side=='L'
        T=G.T
        M,words=tensor(base,h)
        self.M=M
        b=len(base);n=len(M);q=len(M[0])
        self.n=n;self.q=q;self.words=words
        self.a=list(range(n))
        self.E=[(k,i) for k in self.a for i in range(q)]
        self.port={e:(side,'p',e) for e in self.E}
        a=self.a
        def block(tag):return [(side,tag,x) for x in a]
        self.U=U=block('U');self.V=V=block('V')
        self.Z=Z=block('Z');self.D=D=block('D')
        self.C=C={}
        for j in range(h):
            for r in range(2*n):
                cell=C[j,r]=[(side,'bit',j,r,t) for t in range(b)]
                for x in cell:G.vertex(x,1)
            for r in range(2*n):
                for t,x in enumerate(C[j,r]):
                    for r2 in range(r,2*n):
                        for t2,y in enumerate(C[j,r2]):
                            if r==r2 and t2<=t:continue
                            if t!=t2:G.forbid(x,y)
        for x in U+Z+D:G.vertex(x,1)
        for x in V:G.vertex(x,1 if G.double else 2)
        G.clique(Z);G.clique(D)
        for i in a:
            G.forbid(Z[i],V[i] if left else U[i])
        for (j,r),cell in C.items():
            for t,x in enumerate(cell):
                A,B=zip(*base[t])
                for i,w in enumerate(words):
                    if w[j] not in A:G.forbid(x,U[i])
                    if w[j] not in B:G.forbid(x,V[i])
                    if w[j] not in (B if left else A):G.forbid(x,Z[i])
        for k,i in self.E:
            u,v=M[k][i]
            p=self.port[k,i]
            G.vertex(p,pool=(side,'out',v))
            if left:
                G.arc(U[u],p,1)
                G.arc(D[k],p,2)
            elif G.double:
                G.arc(U[u],p,5)
                g=('relay',k,i)
                G.vertex(g,pool=('relay',k))
                G.arc(p,g,1)
            else:
                G.arc(U[u],p,T-2)
                G.arc(p,D[k],T-3+i)
        for v in range(n):
            if G.pools.get((side,'out',v)):
                G.group((side,'out',v),V[v],T-2 if left else T-6 if G.double else 1)
            if not left and G.double:G.group(('relay',v),D[v],T-6)
        self.base=2*n*h*(b-1)+2*(n-1)+2*n-q
        self.left=left

    def isolate(self,e):
        k,i=e
        y=self.words[k]
        F={v for (j,r),row in self.C.items() for t,v in enumerate(row) if y[j]!=t}
        F.update(set(self.D)-{self.D[k]})
        u,v=self.M[k][i]
        w=v if self.left else u
        F.update(set(self.Z)-{self.Z[w]})
        A,B=zip(*self.M[k])
        F.update(x for j,x in enumerate(self.U) if j not in A)
        F.update(x for j,x in enumerate(self.V) if j not in B)
        F.add((self.V if self.left else self.U)[w])
        F.update(self.port[k,t] for t in range(self.q) if t!=i)
        assert len(F)==self.base
        return F

def component(base,h=1,double=False,T=None):
    if T is None:T=8 if double else 5
    assert T>=(8 if double else 5)
    G=DAG(T);G.double=double
    G.rt=R=Selector(G,base,h,'R')
    if double:
        G.lt=L=Selector(G,base,h,'L')
        source=L.port
        G.cost=R.base+L.base
        left=L.isolate
    else:
        source={i:('A',i) for i in range(R.n)}
        for x in source.values():G.vertex(x,1)
        G.clique(list(source.values()))
        G.cost=R.base+R.n-1
        left=lambda i:set(source.values())-{source[i]}
    G.blocks={}
    for f,y in R.port.items():
        for e,x in source.items():
            v=('bridge',e,f)
            G.vertex(v,pool=('gate',f))
            G.arc(x,v,1)
            G.blocks[e,f]=v
        G.group(('gate',f),y,1)
    G.isolate=lambda e,f: left(e)|R.isolate(f)
    G.finish()
    assert reconstruct(G.ranked())==G.g
    return G

def check_witnesses(G,skip=1,full=False):
    count=0
    for num,((e,f),v) in enumerate(G.blocks.items()):
        if num%skip:continue
        F=G.isolate(e,f)
        assert v not in F and len(F)==G.cost
        assert G.longest(F)>=G.T and G.longest(F|{v})<G.T,(G.T,e,f)
        if full:
            P=G.certificates()
            surviving=[p for p in P if p.isdisjoint(F)]
            assert len(surviving)==1 and v in surviving[0]
        count+=1
    return count
