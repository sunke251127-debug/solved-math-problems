"""An independent finite verifier for data/five_arms.json.

No project imports. A vertex is the unordered triple of hexagon centers
meeting there. The checker enumerates the maximum independent sets of
each small piece and derives equivalence of vertex bits by their truth
tables. It does not contract SCCs or rely on the pivot order.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json


D = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
O = (0,0)


def pts(L):
    U = set(map(tuple, L))
    assert len(U) == len(L)
    return U


def add(p,q):
    return p[0]+q[0], p[1]+q[1]


def move(A,v):
    return {add(p,v) for p in A}


def around(p):
    return [add(p,d) for d in D]


def touching(A,B):
    return [(p,q) for p in A for q in around(p) if q in B]


def regions(A):
    todo = set(A)
    while todo:
        q = [todo.pop()]
        for p in q:
            new = todo.intersection(around(p))
            q.extend(new)
            todo -= new
        yield set(q)


def graph(A):
    parts,colour = {},{}
    edges = defaultdict(set)
    for p in sorted(A):
        w = around(p)
        u = [tuple(sorted([p,w[i],w[(i+1)%6]])) for i in range(6)]
        parts[p] = set(u)
        for i,v in enumerate(u):
            assert colour.setdefault(v,i%2) == i%2
            edges[v].update((u[i-1],u[(i+1)%6]))
    assert len(list(regions(A))) == 1
    assert 2*(len(edges)+len(A)-1) == sum(map(len,edges.values()))
    return parts,colour,edges


def matching(g,c,omit):
    V = set(g)-omit
    black = {p for p in V if c[p]==0}
    assert len(V)==2*len(black)
    owner = {}
    for a in sorted(black):
        # Alternating BFS, retaining a predecessor for each reached white vertex.
        Q = [a]
        prev = {}
        back = {}
        done = False
        for x in Q:
            for y in sorted(g[x]&V):
                if y in prev: continue
                prev[y] = x
                if y in owner:
                    z = owner[y]
                    back[z] = y
                    Q.append(z)
                else:
                    while True:
                        b = prev[y]
                        owner[y] = b
                        if b==a: break
                        y = back[b]
                    done = True
                    break
            if done: break
        assert done
    assert set(owner.values())==black and set(owner)==V-black
    assert all(b in g[y] for y,b in owner.items())
    return sorted((u,v) for v,u in owner.items())


def assignments(g,pairs):
    # A maximum set chooses exactly one vertex per matched edge.
    where = {v:(i,j) for i,e in enumerate(pairs) for j,v in enumerate(e)}
    implications = {v:[pairs[i][1-j] for u in g[v] for i,j in [where[u]]] for v in g}
    def force(v,U):
        queue = [v]
        for w in queue:
            if w in U: continue
            i,j = where[w]
            if pairs[i][1-j] in U: return False
            U.add(w)
            queue.extend(implications[w])
        return True
    def branch(U):
        if len(U)==len(pairs):
            assert all(g[v].isdisjoint(U) for v in U)
            yield U
            return
        u,v = next(e for e in pairs if U.isdisjoint(e))
        for w in (u,v):
            V = U.copy()
            if force(w,V): yield from branch(V)
    return list(branch(set()))


class Block:
    def __init__(self,A):
        self.A = A
        faces,self.c,self.g = graph(A)
        self.V = set(self.g)
        pairs = matching(self.g,self.c,set())
        U = assignments(self.g,pairs)
        bits = {v:sum(1<<i for i,u in enumerate(U) if (v in u)==(self.c[v]==0))
                for v in self.V}
        self.bits = bits
        self.faces = faces
        assert all(bits[x]==bits[y] for x,y in pairs)
        B = sorted(set(bits.values()))
        I = {q:i for i,q in enumerate(B)}
        self.state = [sum(((q>>i)&1)<<I[q] for q in B) for i in range(len(U))]
        self.rows = set(self.state)
        assert len(self.rows)==len(U) and 0 in self.rows and (1<<len(B))-1 in self.rows
        self.flip = {q:{n for n in self.rows if n^(1<<I[q]) in self.rows} for q in B}
        self.sign = {}
        for q in B:
            v = {x for x in self.rows if (x>>I[q])&1}
            src = v<=self.flip[q]
            snk = self.rows-v<=self.flip[q]
            assert not (src and snk)
            if src or snk: self.sign[q] = int(src)
        self.index = I
        self.room = {q:{p for p,u in faces.items() if all(bits[v]==q for v in u)} for q in self.sign}
        free = A-set.union(*self.room.values())
        self.areas = sorted(regions(free),key=len)
        self.hits = {q:[i for i,H in enumerate(self.areas) if touching(H,R)]
                     for q,R in self.room.items()}

    def color(self,p):
        q, = {self.bits[v] for v in self.faces[p]}
        assert q in self.sign
        return q

    def measure(self,name,ip,op,k):
        assert not ip&op and ip|op <= set(self.sign)
        assert all(sum(self.sign[q]==c for q in self.sign.keys()-ip)==k for c in (0,1))
        def pay(n):
            return sum(n in X and (q not in op or (n>>self.index[q])&1==self.sign[q])
                       for q,X in self.flip.items() if q not in ip)
        floor = min(map(pay,self.rows))
        assert floor==k
        if ip:
            i, = ip
            o, = op
            assert self.hits[i]==[0] and self.hits[o]==[1]
            assert [len(x) for x in self.areas]==[5,10]
            assert [sum(j in z for z in self.hits.values()) for j in (0,1)]==[4,6]
            assert sorted(map(len,self.room.values()))==[2]*8+[4]
            assert all(len(self.room[q])==2*len(z) for q,z in self.hits.items())
        else:
            assert [len(x) for x in self.areas]==[6]
            assert all(z==[0] for z in self.hits.values())
        return [name,len(self.A),len(self.V),len(self.index),len(self.rows),floor]


def link(B,Q,L):
    assert B.V&Q.V==L and L
    i, = {B.bits[v] for v in L}
    j, = {Q.bits[v] for v in L}
    assert B.sign[i]==Q.sign[j]
    # Saturate all fresh vertices independently of the common part.
    matching(Q.g,Q.c,L)
    return i,j


def rotate(x,n):
    for _ in range(n): x = -x[1],x[0]+x[1]
    return x


def linear(B,v,H,w,proof):
    a,lo,hi,margin = proof
    f = lambda x: x[0]*a[0]+x[1]*a[1]
    assert f(v)<=0<=f(w)
    assert max(map(f,B))==lo and min(map(f,H))==hi
    assert max(map(f,D))==margin and lo+margin<hi


def verify(data):
    core = pts(data['core'])
    base = Block(core)
    assert len(core)==24
    heads = list(map(pts,data['heads']))
    caps = list(map(pts,data['caps']))
    assert len(heads)==len(caps)==5
    extras = [x-core for x in heads]
    assert all(not (x&y or touching(x,y)) for x,y in combinations(extras,2))
    A = core.union(*heads)
    assert len(A)==189
    all_vertices = set(graph(A)[2])
    tests = {(a,b):p for a,b,*p in data['separation']}
    assert len(tests)==16
    S = pts(data['repeat'])
    V = (12,-6)
    assert len(S)==35
    B = Block(S)
    U = move(S,V)
    linear(S,O,move(U,V),V,tests[6,6])
    assert not S&U and touching(S,U)==[(V,add(V,(1,0)))]
    W = Block(U)
    out,nxt = link(B,W,B.V&W.V)
    assert len(B.V&W.V)==2
    inp = B.color((1,0))
    assert nxt==W.color(add(V,(1,0)))
    assert out==B.color(V)
    assert B.room[inp]=={(1,0),(2,-1)} and B.room[out]=={V,(12,-7)}
    costs = []
    ports = []
    rays = []
    for j,(H,C) in enumerate(zip(heads,caps),1):
        assert H&core==C and len(H)==35 and len(C)==2 and touching(C,C)
        assert all(y in C for x,y in touching(H-core,core))
        P = Block(H)
        I = set(graph(C)[2])
        parent,i = link(base,P,I)
        ports.append(parent)
        assert C==P.room[i] and C<=base.room[parent]
        p,t,b = data['frames'][j-1]
        assert b is False and 0<=t<6
        a = lambda x: add(p,rotate(x,t))
        v = rotate(V,t)
        assert list(v)==data['offsets'][j-1]
        R = set(map(a,S))
        rays.append((R,v))
        linear(A,O,move(R,v),v,tests[0,j])
        assert not A&R and touching(A,R)==[(tuple(p),a((1,0)))]
        Y = Block(R)
        L = all_vertices&Y.V
        assert len(L)==2
        o,z = link(P,Y,L)
        assert P.room[o]=={tuple(p),a((0,-1))} and z==Y.color(a((1,0)))
        costs.append(P.measure('head'+str(j),{i},{o},4))
    for (i,X),(j,Y) in combinations(enumerate(rays,1),2):
        linear(*X,*Y,tests[i,j])
    assert sorted(map(len,base.room.values()))==[2,4,6,6]
    assert [len(base.room[t]) for t in ports]==[6,6,6,6,4]
    assert ports[0]==ports[1] and ports[2]==ports[3] and len(set(ports))==3
    costs = [base.measure('center',set(),set(ports),2)]+costs+[B.measure('repeat',{inp},{out},4)]
    assert costs==data['local']
    print('PASS. Local maximum independent sets:',sum(x[-2] for x in costs))
    print('Unconditional lower contributions:',[x[-1] for x in costs])


if __name__=='__main__':
    verify(json.loads((Path(__file__).resolve().parents[1]/'data/five_arms.json').read_text('utf8')))
