"""Reconstruct cut and induced-order count certificates for the large root.
The search is heuristic. Lean checks every cut and every count on the
geometry of the supplied clip. No external solvers are needed.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from lean_shapes import FOLDER as FORMAL, precompute, atlas, points, canon
from lean_six_cores import core, picks, describe, models, positions
from lean_banks import witness_shape
from lean_spectra import tables, mesh_body
from lean_menus import port_list, tag_list
from state import states

FOLDER = FORMAL/"twelve"

GEO="""  · decide
  · unfold Layout.lists
    decide +kernel
  · unfold Layout.Correct
    decide +kernel
  · constructor
    · unfold Mesh.Verified
      decide +kernel
    · unfold QuotientData.Paths
      decide +kernel
    · unfold QuotientData.Project
      decide +kernel
    · unfold QuotientData.Exact
      decide +kernel
  · unfold Matrix.legal
    decide +kernel
  · unfold Links.accounts
    decide +kernel
  · decide +kernel
"""


@cache
def shelves(q):
    if q==12:
        from lean_banks import rows
        return [S for _,_,S in rows(6)]
    if q>=8:
        return sum(atlas(precompute(q//2*3-5),q//2)[0],[])
    ans=set()
    for B in core({4:2,5:3,7:6}[q]):
        for V in picks(positions(B),q):
            if describe(B,V)[2]=='leaf':
                ans.add(canon(set(models(B,V))))
    return [witness_shape(S) for S in sorted(ans)]


def port(v):
    i,d=v
    return f'({i},{"true" if d else "false"})'


def analysis(view):
    p,order,up,down=view
    def shuffle(mask):
        return sum(1<<i for i,x in enumerate(order) if mask>>x&1)
    tags=sorted((shuffle(a),shuffle(b)) for a,b in states(p))
    ports=sorted((order.index(t), int(t in p.sources)) for t in p.terminals)
    assert set(ports)==({(i,0) for i,w in enumerate(up) if not w} |
                        {(i,1) for i,w in enumerate(down) if not w})
    return tags,ports


def frozen(post):
    return sum(1<<x for x,_ in post)


def dag(view, queries):
    p,order,up,down=view
    full=(1<<p.n)-1
    initial=sorted({full & ~frozen(Q) for Q in queries})
    vary=0
    for A in initial:
        vary|=A^initial[0]
    reach=[x|y for x,y in zip(up,down)]
    def bits(A):
        while A:
            x=A&-A
            yield x.bit_length()-1
            A^=x
    adj=[sum(1<<j for j in bits(reach[i]) if not ((up[i]&down[j])|(down[i]&up[j])))
         for i in range(p.n)]
    def orders():
        for seed in range(p.n):
            fr=adj[seed]
            seen=1<<seed
            seq=[seed]
            while fr:
                x=min(bits(fr),key=lambda v:((adj[v]&~(seen|fr)).bit_count(),
                                              -(adj[v]&seen).bit_count(),-reach[v].bit_count(),v))
                seen|=1<<x
                fr=(fr|adj[x])&~seen
                seq.append(x)
            assert len(seq)==p.n
            for l in (seq,seq[::-1]):
                yield l
                if vary:
                    yield sorted(l,key=lambda x:not (vary>>x&1))
    def cost(seq):
        done=set()
        def visit(A):
            if A in done:
                return
            done.add(A)
            if A:
                x=next(i for i in seq if A>>i&1)
                visit(A&~(up[x]|1<<x))
                visit(A&~(down[x]|1<<x))
        for A in initial:
            visit(A)
        return len(done)
    seq=min(orders(),key=cost)
    built=[]
    @cache
    def walk(A):
        if A:
            x=next(i for i in seq if A>>i&1)
            a=walk(A&~(up[x]|1<<x))
            b=walk(A&~(down[x]|1<<x))
            row=A,built[a][1]+built[b][1],x,a,b
        else:
            row=0,1,0,0,0
        built.append(row)
        return len(built)-1
    for Q in queries:
        walk(full & ~frozen(Q))
    rows=[]
    for j in range(len(built)-1,-1,-1):
        A,n,x,u,v=built[j]
        rows.append((A,n,x,j-u-1 if A else 0,j-v-1 if A else 0))
    return rows


def guard(tags,ports,n,bound):
    """A short list of pin witnesses, then a binary exclusion tree."""
    hist=Counter()
    witnesses={}
    for a,b in tags:
        f=tuple(p for p in ports if a>>p[0]&1==p[1])
        hist[f]+=1
        killed=[v for v in ports if v not in f and b>>v[0]&1]
        if b.bit_count()<=n:
            for v in killed:
                witnesses.setdefault((v,),(a,b))
        if b.bit_count()<=n+1:
            for vw in combinations(killed,2):
                witnesses.setdefault(vw,(a,b))
    use=set()
    available=[]
    for v in ports:
        if (v,) in witnesses:
            use.add(witnesses[(v,)])
        else:
            available.append(v)
    @cache
    def cold(P):
        return sum(z for f,z in hist.items() if set(f).isdisjoint(P))
    def drop(P,t):
        return tuple(v for v in P if v!=t)
    leaves=[]
    def split(P):
        if cold(P)>=bound:
            leaves.append(P)
            return '.stop'
        cuts=[(u,v) for u,v in combinations(P,2) if (u,v) in witnesses]
        def score(uv):
            u,v=uv
            x,y=cold(drop(P,u)),cold(drop(P,v))
            return min(x,y),max(x,y)
        assert cuts,(P,n,bound,cold(P))
        u,v=max(cuts,key=score)
        use.add(witnesses[(u,v)])
        return f'(.cut {port(u)} {port(v)} {split(drop(P,u))} {split(drop(P,v))})'
    t=split(tuple(available))
    return sorted(use),available,t,leaves


def begin(name,S):
    return f"""import ForkCold

/-! Generated by code/lean_cold.py. -/
namespace Hex.Honey.Grow
open Hex.Table Hex.Frontier Hex.Honey.Charge
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
attribute [local instance 2500] Hex.Table.bounded

def chart{name} : List Pt := {points(S)}
"""


def panel(name,S,view,sizes,F,queries):
    rows=dag(view,queries)
    out=mesh_body('CChart'+name,sizes,F)
    out+=f"def counts : List (CountRow {sizes[2]}) := [\n  "
    out+=',\n  '.join('⟨'+','.join(map(str,r))+'⟩' for r in rows)+']\n\n'
    out+=f"""theorem checked : Desk chart{name} order counts := by
  apply deskCheck mesh order nextStep
"""+GEO
    return out,rows


def basic(q,j,S):
    name=f'{q}x{j}'
    sizes,F,view=tables(S)
    m=sizes[2]
    tags,ports=analysis(view)
    assert len(ports)==q
    goals={4:[(0,2)],5:[(0,11)],7:[(0,18)],8:[(2,10),(3,35)],10:[(4,70)]}[q]
    body=''
    tests=[]
    for n,b in goals:
        L,P,tree,leaves=guard(tags,ports,n,b)
        tests.extend(leaves)
        body+=f'\nnamespace Bound{n}\n'+tag_list(L)+port_list(m,P)
        body+=f"""def plan : Fork {m} := {tree}
theorem result : ColdRule chart{name} {n} {b} := by
  apply checked.cold tags posts plan
  · decide +kernel
  · unfold sweep
    decide +kernel
  · decide +kernel
end Bound{n}
"""
    mesh,rows=panel(name,S,view,sizes,F,tests)
    out=begin(name,S)+mesh+body+f'\nend CChart{name}\nend Hex.Honey.Grow\n'
    return 'ColdChart'+name,out,(len(rows),len(tests),m,len(tags))


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--q',type=int)
    ap.add_argument('--index',type=int)
    args=ap.parse_args()
    for q in [args.q] if args.q else [4,5,7,8,10]:
        batch=[]
        for j,S in enumerate(shelves(q)):
            if args.index is not None and j!=args.index:
                continue
            title,out,info=basic(q,j,S)
            path=FOLDER/(title+'.lean')
            if args.write:
                path.write_text(out,encoding="utf8",newline="\n")
            if path.read_text(encoding="utf8")!=out:
                raise ValueError(path.name)
            batch.append((*info,j))
        print(q,len(batch),'DAG',sum(r[0] for r in batch),'max',max(batch),'max leaves',max(r[1] for r in batch),flush=True)

if __name__=='__main__':
    run()
