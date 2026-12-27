"""Produce a short witness of forcing number at most r from the lattice.
Each non-root matched edge has a single parent and a side proving the
implication from the parent's value. No closure matrix is needed in Lean.
"""
from collections import deque
from lattice import Poset, walk, black
from lean_shapes import axial
from lean57 import digit_list

def bits(a):
    while a:
        t=a&-a
        yield t.bit_length()-1
        a ^= t

def cheaper(P,k):
    """Stop at the first assignment with fewer than k pins."""
    limit=(1<<P.n)-1
    up=[sum(1<<x for x in s) for s in P.up]
    down=[sum(1<<x for x in s) for s in P.down]
    order=sorted(range(P.n),key=lambda x:-(1+len(P.up[x]))*(1+len(P.down[x])))
    def go(one,zero):
        if (one|zero)==limit:
            roots=[i for i in range(P.n) if not (down[i]&one if one>>i&1 else up[i]&zero)]
            if len(roots)<k:
                return one,roots
            return None
        i=next(i for i in order if not ((one|zero)>>i&1))
        return go(one|up[i]|(1<<i),zero) or go(one,zero|down[i]|(1<<i))
    return go(0,0)

def forest(T,P,one,roots):
    X=sorted(P.mate)
    Y=[P.mate[v] for v in X]
    n,h=len(X),len(T)
    mark=[one>>P.block[v]&1 for v in X]
    starts=[next(i for i,v in enumerate(X) if P.block[v]==b) for b in roots]
    idx={v:i for A in [X,Y] for i,v in enumerate(A)}
    ids=[]
    edges=[[] for _ in X]
    matched=[None]*n
    for f,c in enumerate(T):
        vs=walk(c)
        for d in range(6):
            x,y=vs[d],vs[(d+1)%6]
            if black(y):
                x,y=y,x
            i,j=idx[x],idx[y]
            ids.append((i,j))
            if i==j:
                matched[i]=f,d
            assert mark[i]<=mark[j]
            if mark[i]==mark[j]:
                s,t=(i,j) if mark[i] else (j,i)
                edges[s].append((t,f,d))
    info={i:(0,0,0) for i in starts}
    queue=deque(starts)
    while queue:
        i=queue.popleft()
        for j,f,d in edges[i]:
            if j not in info:
                info[j]=(info[i][0]+1,f,d)
                queue.append(j)
    assert len(info)==n
    return X,Y,ids,matched,mark,starts,[info[i] for i in range(n)]

def witness(name,T,k,assignment=None):
    P=Poset(T)
    one,roots=cheaper(P,k) if assignment is None else assignment
    X,Y,ids,matched,mark,starts,paths=forest(T,P,one,roots)
    h,n,r=len(T),len(X),len(starts)
    # The model may have negative coordinates here.
    A,B=list(map(axial,X)),list(map(axial,Y))
    dx=-min(x for x,y in T+A+B)
    dy=-min(y for x,y in T+A+B)
    width=1+max(y+dy for x,y in A+B)
    def vn(v,c):
        x,y=v
        return 2*((x+dx)*width+y+dy)+c
    key={vn(v,c):i for c,Z in enumerate([B,A]) for i,v in enumerate(Z)}
    def num(values):
        return digit_list(list(values),False)
    def pair(coords):
        return num(x+dx for x,y in coords),num(y+dy for x,y in coords)
    vt=num(key.get(i,0) for i in range(max(key)+1))
    a,b=pair(T)
    x,y=pair(A)
    u,v=pair(B)
    s,t=map(num,zip(*ids))
    m,q=map(num,zip(*matched))
    z,f,d=map(num,zip(*paths))
    return f"""
namespace {name}
def point (a b j : ℕ) : Pt :=
  ((digit a j : ℤ)-({dx}),(digit b j : ℤ)-({dy}))

def net : Mesh {h} {n} where
  cell := fun i => point {a} {b} i.val
  tag := fun _ => 0
  atTag := fun _ => 0
  first := fun _ => 0
  width := fun _ => 0
  pt := fun i b => if b then point {x} {y} i.val
    else point {u} {v} i.val
  index := fun v => pick {n-1} {vt}
    (((v.2.1+({dx})).toNat*{width}+(v.2.2+({dy})).toNat)*2+(if v.1 then 1 else 0))
  idAt := fun j a b => pick {n-1} (if b then {s} else {t}) (6*j.val+a.val)
  mc := fun i => pick {h-1} {m} i.val
  md := fun i => pick 5 {q} i.val

def pins : Mesh.Forest {h} {n} {r} where
  sign := fun i => decide (digit {num(mark)} i.val=1)
  root := fun i => pick {n-1} {num(starts)} i.val
  rank := fun i => digit {z} i.val
  face := fun i => pick {h-1} {f} i.val
  side := fun i => pick 5 {d} i.val
"""

def exclude(name,T,k,label):
    return witness(name,T,k)+f"""
theorem exclude : ¬ Optimal ({label}).toFinset {k} := by
  apply net.exclude pins (by decide)
  · unfold Layout.lists
    decide +kernel
  · unfold Mesh.Verified
    decide +kernel
  · unfold Mesh.Monotone
    decide +kernel
  · unfold Mesh.Follows
    decide +kernel
end {name}
"""
