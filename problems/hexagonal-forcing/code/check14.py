"""Compare direct vertex-subset calculations, the 14-cell census and the family."""
from lattice import *
import csv, sys, json, argparse
from collections import Counter
sys.path.insert(0,str(ROOT/'previous'))
from check_cases import optima, forcing_counts
from family import construction

def rows(fn):
    with (ROOT/'data'/fn).open(encoding='utf-8-sig') as f:return list(csv.DictReader(f))

def analyse():
    old=rows("summary14.csv")
    stated=[(10,30086,0,0),(11,141229,0,0),(12,669584,0,0),(13,3198256,17,1),(14,15367577,336,9)]
    assert [tuple(int(r[t]) for t in ('h','free_disks','f2','perfect_f2')) for r in old[-5:]]==stated
    cases=rows("hard14.csv")
    assert Counter(x['hexagons'] for x in cases)=={'13':17,'14':336}
    base=canon(construction(2)[0])
    canonical=set();out=[]
    for x in cases:
        S=dec(x['cells'])
        assert len(S)==int(x['hexagons']) and valid(S)
        c=canon(S)
        assert c not in canonical
        canonical.add(c)
        fam=optima(adjacency(S))
        assert len(fam)==int(x['maximum_sets'])
        assert len(adjacency(S))==int(x['vertices'])
        # Test the definition of forcing number 2 without a separate matching.
        assert len(fam)>1
        assert all(sum(v in I for I in fam)!=1 for v in adjacency(S))
        assert any(sum(u in I and v in I for I in fam)==1
                   for I in fam for u,v in combinations(I,2))
        pm=perfect(adjacency(S)) is not None
        assert pm==bool(int(x['perfect']))
        if not pm:continue
        P=Poset(S)
        hist=P.dist()
        assert hist==forcing_counts(fam)
        assert min(hist)==2 and sum(hist.values())==len(fam)
        if len(S)==13:
            assert c==base
            continue
        removable=[p for p in sorted(S) if canon(S-{p})==base]
        out.append(dict(id=len(out)+1,cells=enc(S),vertices=len(P.g),sources=len(P.sources),
                        sinks=len(P.sinks),blocks=P.n,max_sets=len(fam),hist=hist,
                        removable=removable,**P.profile()))
    assert len(out)==9 and sum(bool(t['removable']) for t in out)==3
    return out

def family():
    results=[]
    for k in range(2,9):
        for extra in (0,1,3):
            S,_,_=construction(k,extra)
            P=Poset(S)
            hist=P.dist()
            expect=({2:8,3:4} if k==2 else
                {k:2**(k+1)-2,k+1:2**(k+2)-2,k+2:2**(k+1)+2,k+3:2})
            assert hist==expect and len(S)==9*k-5+extra
            results.append(dict(k=k,extra=extra,cells=enc(S),order=len(P.g),hist=hist,
                            optimum_count=sum(hist.values()),**P.profile()))
    print('21 family members PASS')
    return results

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    for fn,content in (('nine14.json',analyse()),('old21.json',family())):
        path=ROOT/'data'/fn
        txt=json.dumps(content,ensure_ascii=False,indent=2)+'\n'
        if args.write:path.write_text(txt,encoding='utf8')
        else:assert txt==path.read_text(encoding='utf8')
        if len(content)==9:
            for t in content: print(t['id'],t['vertices'],t['hist'],t['removable'],t['units'],t['parts'])
    print('353 independent-set instances checked. 9 matchable 14-cell cases. 3 admit deletion to the 13-cell minimum.')
