"""Perfect-matchable benzenoids with prescribed independent forcing number.
Python 3.10+, standard library only. Does not use the predicted chain states to solve.
Coordinates (q,r) for a hexagon correspond to centre (2*q+r,3*r). Multiply the first
physical coordinate by sqrt(3) when plotting. Vectors are listed cyclically.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import csv
import io

OFF = ((0,2),(1,1),(1,-1),(0,-2),(-1,-1),(-1,1))


def require(b, msg):
    if not b:
        raise AssertionError(msg)


def cells(m, extra=0):
    """m=0 gives a triangulene with tail, m=1 a straight chain.
    For m>=2, consecutive rows of hexagon chains are linked by a single cell.
    """
    require(m >= 0 and extra >= 0, "invalid shape")
    if m==0:
        return {(0,0)} | {(x,1) for x in range(-1-extra,1)}
    if m==1:
        return {(x,0) for x in range(extra+1)}
    out = {(3*j,0) for j in range(m-1)}
    for i in range(m):
        left, right = 3*max(0,i-1), 3*min(i,m-2)
        r = 1 if i%2==0 else -1
        lo = left - int(r==1) - (extra if i==0 else 0)
        hi = right + int(r==-1)
        out.update((x,r) for x in range(lo,hi+1))
    return out


def boundary(cell):
    q,r=cell
    return [(2*q+r+dx,3*r+dy) for dx,dy in OFF]


def graph(shape):
    # Build from the union of all six boundary edges, then check the outer contour.
    mult=Counter()
    for c in shape:
        b=boundary(c)
        mult.update(tuple(sorted((u,v))) for u,v in zip(b,b[1:]+b[:1]))
    g=defaultdict(set)
    fringe=defaultdict(set)
    for (u,v),m in mult.items():
        require(m in (1,2),"double overlap")
        g[u].add(v)
        g[v].add(u)
        if m==1:
            fringe[u].add(v)
            fringe[v].add(u)
    def connected(h):
        seen=set()
        todo=[next(iter(h))]
        while todo:
            v=todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(h[v]-seen)
        return len(seen)==len(h)
    require(connected(g) and connected(fringe),"disconnected graph or multiple contours")
    require(all(len(x)==2 for x in fringe.values()),"outer boundary not a cycle")
    require(len(g)-len(mult)+len(shape)==1, "hole")
    require(all(2<=len(n)<=3 for n in g.values()),"lattice degree")
    for u,v in mult:
        require({u[1]%3,v[1]%3}=={1,2},"not bipartite by row")
    return dict(g)


def maximum_matching(g):
    # Standard augmenting paths. Colour y = 1 (mod 3) forms the left side.
    right={}
    def find(u,visited):
        for v in sorted(g[u]):
            if v in visited:
                continue
            visited.add(v)
            if v not in right or find(right[v],visited):
                right[v]=u
                return True
        return False
    for v in sorted(g):
        if v[1]%3==1:
            find(v,set())
    mate=dict(right)
    mate.update((u,v) for v,u in right.items())
    require(all(mate[mate[x]]==x and mate[x] in g[x] for x in mate),"not a matching")
    return mate


def solve(g):
    """Use a matching upper bound and enumerate all independent sets attaining it.
    Every unmatched vertex must be included and each matching edge contributes one end.
    """
    mate=maximum_matching(g)
    rem=set(g)-mate.keys()
    pairs=sorted((x,y) for x,y in mate.items() if x<y)
    def rec(partial,pending):
        s=set(partial)
        while pending:
            v=pending.pop()
            if v in s:
                continue
            if g[v] & s:
                return
            s.add(v)
            for u in g[v]:
                if u not in mate:
                    return
                if mate[u] not in s:
                    pending.append(mate[u])
        for x,y in pairs:
            if x not in s and y not in s:
                yield from rec(s,[x])
                yield from rec(s,[y])
                return
        require(len(s)==len(g)-len(pairs),"matching bound")
        yield frozenset(s)
    solutions=list(rec(set(),list(rem)))
    require(solutions and len(set(solutions))==len(solutions),"missing or duplicate optimum")
    return mate,solutions


def force_distribution(g,sol):
    # A forcing subset of I hits every difference I-J for J != I.
    # Remove redundant supersets. Hitting disjoint differences needs exactly one per set.
    index={v:i for i,v in enumerate(sorted(g))}
    masks=[sum(1<<index[v] for v in I) for I in sol]
    @lru_cache(None)
    def min_hits(ds):
        if not ds:
            return 0
        used=0
        for d in ds:
            if used & d:
                break
            used |= d
        else:
            return len(ds)
        # Exact fallback; try each distinct coverage pattern for the first difference.
        cand=set()
        x=ds[0]
        while x:
            b=x&-x
            x^=b
            cand.add(tuple(d for d in ds if not (b&d)))
        return 1+min(min_hits(t) for t in cand)
    counts=Counter()
    for I in masks:
        ds=sorted({I&~J for J in masks if J!=I},key=lambda x:(x.bit_count(),x))
        reduced=[]
        for d in ds:
            if not any(u&d==u for u in reduced):
                reduced.append(d)
        counts[min_hits(tuple(reduced))]+=1
    return counts


def predicted(m):
    if not m:
        return Counter({0:1})
    counts=Counter()
    for b in range(1<<m):
        if b & (b<<1):
            continue
        neighbours=((b<<1)|(b>>1))&((1<<m)-1)
        counts[m-neighbours.bit_count()]+=1
    return counts


def check(m,extra):
    shape=cells(m,extra)
    g=graph(shape)
    mate,sol=solve(g)
    dist=force_distribution(g,sol)
    require(dist==predicted(m), f"spectrum multiplicity {m}, {extra}, {dist}")
    require(set(dist)==set(range((m+2)//3,m+1)), "spectrum support")
    require((len(mate)==len(g))==(m>0),"perfect matching")
    if m>=2:
        require(len(shape)==6*m-7+extra and len(g)==22*m-24+4*extra,"size")
    return [m,extra,len(shape),len(g),len(mate)//2,len(sol[0]),len(sol),min(dist),max(dist),
            " ".join(f"{k}={dist[k]}" for k in sorted(dist))]


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    f=io.StringIO()
    writer=csv.writer(f,lineterminator="\n")
    writer.writerow(["chains","extra","hexagons","vertices","matching","alpha","max_sets",
                     "min_force","max_force","force_distribution"])
    for m in range(13):
        for extra in (0,1,4,11):
            row=check(m,extra)
            writer.writerow(row)
            if extra==0:print(*row)
    path=Path(__file__).with_name("hexagons.csv")
    if args.write:path.write_bytes(f.getvalue().encode())
    else:require(f.getvalue()==path.read_text(encoding="utf-8"),"data mismatch")
    print("52 checks PASS")


if __name__=="__main__":
    main()
