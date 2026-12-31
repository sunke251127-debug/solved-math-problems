"""Cross-check antichain certificates against explicit rejection-world search."""
from instances import offline,subdivision
from two import exact
from oracle import build
from itertools import combinations
from random import Random

from pathlib import Path
import json
OUT=Path(__file__).resolve().parent/'结果'

def verify(g,kind,log,all_goals):
    L,F=offline(g,2)
    if F<=0:return
    stats=log.setdefault(kind,dict(graphs=0,targets=0,diff_1=0,diff_2=0,diff_3=0,diff_inf=0))
    stats['graphs']+=1
    for T in (range(1,F+1) if all_goals else [F]):
        for normal in ([0]+list(range(T+1,L+1)) if all_goals else [0,L]):
            least,fixed,clear,*_=build(g,2,T,normal)
            a,b,c,d,e=exact(g,T,normal,profile=True)
            vals=[least(mode) for mode in [0,1,2]]
            clear()
            vals.extend([least(3),least(max(c,1))])
            assert vals==[a,b,c,d,e],(kind,g,T,normal,vals,(a,b,c,d,e))
            if d<c or e<d:print('More rounds',g,T,normal,vals,flush=True)
            assert a<=e<=d<=c<=b<=a*(T-1)
            stats['targets']+=1
            stats['diff_1']+=b>a
            stats['diff_2']+=c>a
            stats['diff_3']+=d>a
            stats['diff_inf']+=e>a

def run():
    report={}
    rng=Random(768924)
    # All topologically sorted DAGs on 5 vertices plus a root adjacent to all.
    for n in range(3,6):
        options=list(combinations(range(n),2))
        for h in range(1<<len(options)):
            g=[{} for _ in range(n)]+[dict.fromkeys(range(n),1)]
            for e,(x,y) in enumerate(options):
                if h>>e&1:g[x][y]=1
            verify(g,'ordered_unit',report,True)
    print(report,flush=True)
    for n in [5,6,7,8,9]:
        for j in range(125):
            g=[{} for _ in range(n)]+[{i:rng.randint(1,3) for i in range(n) if rng.random()<.72}]
            for x,y in combinations(range(n),2):
                if rng.random()<.35:g[x][y]=rng.randint(1,4)
            verify(g,'weighted',report,n<=7)
    verify(subdivision(2,2).graph,'bridge',report,False)
    print(report,flush=True)
    (OUT/'cross.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n',encoding='utf8')
if __name__=='__main__': run()
