"""Local criterion for the k == 3 (mod 4) equality family.
Subtract only flips that an attached four-terminal region can prevent.
For each of 64 port subsets store the minimum and a local assignment attaining it.
"""
from state import *
import json,argparse

def generate():
    shapes=json.loads((ROOT/'data'/'regions6.json').read_text())['list']
    out=[]
    for i,x in enumerate(shapes,1):
        P=Poset(dec(x['shape']))
        assert len(P.sources)==len(P.sinks)==3
        rows=dict(states(P))
        assert len(rows)==sum(x['dist'].values())
        val=robust(P)
        for a,u in rows.items():
            assert u==sum(1<<v for v in range(P.n) if a^(1<<v) in rows)
        maximal=[L for L in val if val[L]==3 and not any(val[M]==3 and set(L)<set(M) for M in val)]
        cases=[]
        for L,d in val.items():
            def cost(a):
                return sum(1 for j in range(P.n) if a^(1<<j) in rows and
                   (j not in L or bool((a>>j)&1)==(j in P.sources)))
            a=min(rows,key=cost)
            assert cost(a)==d
            cases.append([list(L),d,a])
        h=dict(id=i,shape=x['shape'],variables=[sorted(P.blocks[j]) for j in range(P.n)],
            ports=[dict(index=j,source=j in P.sources,cap=enc(P.inter[j])) for j in sorted(P.terminals)],
            eligible=maximal,cases=cases)
        print('piece',i,'eligible',sum(d==3 for d in val.values()),'maximal',maximal,flush=True)
        out.append(h)
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    txt=json.dumps(generate(),separators=(',',':'))+'\n'
    path=ROOT/'data'/'ports6.json'
    if args.write:path.write_text(txt,encoding='utf8')
    else:assert path.read_text(encoding='utf8')==txt
