"""Individual thresholds via a bipartite graph of end-layer contacts.

Python 3.10+, standard library. Input is the same as for layers.py.
Each middle student used in any route must have exactly one predecessor
and one successor. Students on no route are allowed and have threshold infinity.
For arbitrary layer networks use layers.py instead.
"""
from collections import Counter,defaultdict,deque
from pathlib import Path
import argparse,csv,json,math
from layers import Layers,crossing


def cover(edges,removed=()):
    """Maximum matching and minimum vertex cover after removing specified ends."""
    out=defaultdict(list)
    for u,v in edges:
        if u not in removed and v not in removed:out[u].append(v)
    mate={}
    while True:
        q=deque(u for u in out if u not in mate)
        prev=dict.fromkeys(q)
        last=None
        while q and last is None:
            u=q.popleft()
            for v in out[u]:
                if v in prev:continue
                prev[v]=u
                if v not in mate:
                    last=v
                    break
                nxt=mate[v]
                prev[nxt]=v
                q.append(nxt)
        if last is None:break
        v=last
        while v is not None:
            u=prev[v]
            mate[u]=v
            mate[v]=u
            v=prev[u]
    C=set(out).symmetric_difference(prev)
    M=[(u,mate[u]) for u in out if u in mate]
    if (len(C)!=len(M) or len({v for u,v in M})!=len(M) or
        not all(v in out[u] for u,v in M) or
        any(u not in C and v not in C for u,L in out.items() for v in L)):
        raise ArithmeticError('The matching and cover certificates disagree')
    return C,M


def grouped(graph):
    G=defaultdict(list)
    used=set()
    for u,b,v in graph.routes:
        if b in used:
            raise ValueError('Middle student on several routes. Use layers.py for this input.')
        used.add(b)
        G[u,v].append(b)
    return G


def audit(graph):
    """Return (t, one minimum cut, thresholds, minimum witnesses, restored routes, stats)."""
    G=grouped(graph)
    neigh=defaultdict(set)
    for u,v in G:
        neigh[u].add(v)
        neigh[v].add(u)
    calls=0
    def residual(removed):
        nonlocal calls
        calls+=1
        return cover(G,removed)[0]
    cut=residual(set())
    t=len(cut)
    best=[math.inf]*graph.n
    witness=[() for _ in best]
    path=[() for _ in best]
    ends=[[u for u in part if u in neigh] for part in (graph.left,graph.right)]
    for side,opposite in (ends,ends[::-1]):
        complete=len(side)==t
        if complete:all_side=tuple(side)
        for x in opposite:
            N=neigh[x]
            C=all_side if complete else tuple(sorted(N|residual(N)))
            for a in N:
                if best[a]<=len(C):continue
                u,v=(a,x) if (a,x) in G else (x,a)
                best[a]=len(C)
                witness[a]=C
                path[a]=(u,G[u,v][0],v)
    for (u,v),group in G.items():
        excl=neigh[u]|neigh[v]
        C=tuple(sorted((excl-{u,v})|residual(excl)|set(group)))
        for b in group:
            best[b]=len(C)
            witness[b]=C
            path[b]=(u,b,v)
    return (t,tuple(sorted(cut)),best,witness,path,
            {'contacts':len(G),'matching_calls':calls,'routes':len(graph.routes)})


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',nargs='?',type=Path)
    p.add_argument('--budget',type=int,default=13)
    p.add_argument('--csv',type=Path,help='Create a new UTF-8 CSV file with witnesses')
    a=p.parse_args()
    if a.budget<0:p.error('Budget must be nonnegative')
    try:
        g=Layers(json.loads(a.input.read_text(encoding='utf-8-sig')) if a.input else crossing(extra=7))
        t,_,best,N,path,stats=audit(g)
    except (ValueError,OSError) as exc:p.error(str(exc))
    print('Students',g.n,'minimum blocking size',t,stats)
    print('Counts by first pivotal budget',dict(sorted(Counter(best).items())))
    print('Budget',a.budget,'pivotal',sum(v<=a.budget for v in best))
    if a.csv:
        def cell(s):
            return "'"+s if s.lstrip().startswith(('=','+','-','@')) else s
        def encode(ids):return json.dumps([g.names[j] for j in ids],ensure_ascii=False)
        try:
            with a.csv.open('x',newline='',encoding='utf-8-sig') as f:
                out=csv.writer(f,lineterminator='\n')
                out.writerow(['学生','首次相关的预算','本次可能影响结果','最小见证名单','仅被该学生阻断的路线'])
                for i,name in enumerate(g.names):
                    out.writerow([cell(name),best[i] if best[i]<math.inf else '无',
                        '是' if best[i]<=a.budget else '否',encode(N[i]),encode(path[i])])
        except OSError as exc:p.error(str(exc))


if __name__=='__main__':main()
