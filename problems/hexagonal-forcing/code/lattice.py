"""Hexagonal disks and the bipartite implication digraph. No third-party imports."""
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
OFF=((0,2),(1,1),(1,-1),(0,-2),(-1,-1),(-1,1))

def step(p,i):
    x,y=D[i%6]
    return p[0]+x,p[1]+y

def near(p):
    return {step(p,i) for i in range(6)}

def walk(p):
    return [(2*p[0]+p[1]+x,3*p[1]+y) for x,y in OFF]

def black(v): return v[1]%3==1

def adjacency(cells):
    g=defaultdict(set)
    for c in cells:
        cycle=walk(c)
        for v,w in zip(cycle,cycle[1:]+cycle[:1]):
            g[v].add(w);g[w].add(v)
    return dict(g)

def components(S,nb=near):
    S=set(S);groups=[]
    while S:
        x=S.pop(); q=[x];u={x}
        while q:
            new=set(nb(q.pop())) & S
            S-=new;u|=new;q.extend(new)
        groups.append(frozenset(u))
    return sorted(groups,key=lambda x:(len(x),sorted(x)))

def valid(S):
    if len(components(S))!=1:return False
    g=adjacency(S)
    return len(g)-sum(len(n) for n in g.values())//2+len(S)==1

def canon(S):
    rr=[]
    for _ in range(6):
        for h in S,{(r,q) for q,r in S}:
            a,b=min(h)
            rr.append(tuple(sorted((x-a,y-b) for x,y in h)))
        S={(-r,q+r) for q,r in S}
    return min(rr)

def enc(S):
    return ' '.join(str(q)+':'+str(r) for q,r in sorted(S,key=lambda p:p[::-1]))
def dec(s):
    return frozenset(tuple(map(int,p.split(':'))) for p in s.split())

def perfect(g):
    match={}
    def augment(x,S):
        for y in sorted(g[x]-S):
            if y in S:continue
            S.add(y)
            if y not in match or augment(match[y],S):
                match[y]=x
                return True
        return False
    if not all(augment(v,set()) for v in sorted(g) if black(v)) or 2*len(match)!=len(g):
        return None
    return {y:x for x,y in match.items()}

class Poset:
    """Floyd closure by Python bitsets, grouping equivalent matched edges."""
    def __init__(self,S):
        self.S=frozenset(S)
        assert valid(self.S)
        self.g=g=adjacency(self.S)
        self.mate=mate=perfect(g)
        if mate is None: raise ValueError('no perfect matching')
        pairs=sorted(mate)
        idx={v:i for i,x in enumerate(pairs) for v in [x,mate[x]]}
        rows=[sum(1<<idx[w] for w in g[x]) for x in pairs]
        for j in range(len(rows)):
            for i,row in enumerate(rows):
                if row&(1<<j):rows[i]|=rows[j]
        ids={a:i for i,a in enumerate(dict.fromkeys(rows))}
        self.n=len(ids)
        self.block=block={v:ids[rows[j]] for v,j in idx.items()}
        self.blocks=tuple(frozenset(v for v in g if block[v]==i) for i in range(self.n))
        self.arc={(block[v],block[w]) for v in pairs for w in g[v] if block[v]!=block[w]}
        self.up=u=[{ids[rows[i]] for i in range(len(pairs)) if a>>i&1}-{ids[a]} for a in ids]
        self.down=d=[{j for j in range(self.n) if i in u[j]} for i in range(self.n)]
        self.sources={i for i in range(self.n) if not d[i]}
        self.sinks={i for i in range(self.n) if not u[i]}
        self.terminals=t=self.sources|self.sinks
        self.inter=inter={i:set() for i in t}
        self.touch=touch={i:set() for i in t}
        self.faces=outside={}
        for p in self.S:
            w={block[v] for v in walk(p)}
            if len(w)==1 and w<=t:inter[next(iter(w))].add(p)
            else:
                outside[p]=w&t
                for i in w&t:touch[i].add(p)
        self.other=components(outside)

    def dist(self):
        """Enumerate upper sets by splitting on the largest upset/downset pair."""
        limit=(1<<self.n)-1
        up=[sum(1<<x for x in s) for s in self.up]
        down=[sum(1<<x for x in s) for s in self.down]
        order=sorted(range(self.n),key=lambda x:-(1+len(self.up[x]))*(1+len(self.down[x])))
        hist=Counter()
        def go(one,zero):
            if (one|zero)==limit:
                h=sum(not (down[i]&one if one>>i&1 else up[i]&zero) for i in range(self.n))
                hist[h]+=1
                return
            i=next(i for i in order if not ((one|zero)>>i&1))
            go(one|up[i]|(1<<i),zero)
            go(one,zero|down[i]|(1<<i))
        go(0,0)
        return dict(sorted(hist.items()))

    def profile(self):
        assert self.n>=2
        m=len(self.terminals)
        z,x,y=[sum(len(v)==i for v in self.faces.values()) for i in range(3)]
        assert x+y+z==len(self.faces)
        units=[]
        for c in self.other:
            t=set().union(*(self.faces[p] for p in c))
            units.append((len(t),sum(len(self.faces[p])==0 for p in c),
                sum(len(self.faces[p])==1 for p in c),sum(len(self.faces[p])==2 for p in c)))
        pieces=[]
        for i in self.terminals:
            b,d=len(self.inter[i]),len(self.touch[i])
            r=sum(not c.isdisjoint(self.touch[i]) for c in self.other)
            pieces.append((b,d,r))
        return dict(m=m,z=z,x=x,y=y,w=len(self.S)-m-z-2*x-3*y,
                    parts=sorted(pieces),units=sorted(units))
