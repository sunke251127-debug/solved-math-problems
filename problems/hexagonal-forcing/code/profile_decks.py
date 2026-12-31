"""All inclusion-minimal sets measuring the five ternary profiles.

Scan the 17 possible nonconstant positions directly. Independently verify
the same answers by the transversal recurrence used by lean_meadow.py.
"""
import argparse
from itertools import combinations
import json
from triple_oracle import LABEL, DATA, ALL, answer
from decks10 import minimal, bits, subset, dual, spare, tally, firsts


def report():
    assert len(ALL)==17
    pairs={}
    for i,j in combinations(range(32),2):
        if LABEL[i]==LABEL[j]:
            continue
        t=sum(1<<l for l,m in enumerate(ALL) if answer(i,m)!=answer(j,m))
        assert t
        pairs.setdefault(t,[i+1,j+1])
    base=minimal(pairs)
    direct=[0]*(1<<len(ALL))
    antichains=[[] for _ in range(4)]
    for mask in range(1,len(direct)):
        d=min((mask&t).bit_count() for t in base)
        assert d<=3
        direct[mask]=d
        if d and all(direct[mask^b]<d for b in bits(mask)):
            antichains[d].append(mask)
    table=[]
    F=base
    for d in range(1,4):
        W=dual(F)
        assert antichains[d]==list(W)
        print("Distance",d,"clauses",len(F),"minimal",tally(W))
        table.append(dict(distance=d,clauses=[subset(t) for t in F],
                          sizes=tally(W),shortest=sorted(firsts(W,set())),
                          minimal=[subset(w) for w in W]))
        F=spare(F)
    assert F==(0,)
    assert [len(t["minimal"]) for t in table]==[96,37,2]
    assert [len(t["shortest"]) for t in table]==[7,4,2]
    return dict(positions=ALL,witnesses=[pairs[t] for t in base],levels=table)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    file=DATA/"profile_decks.json"
    text=json.dumps(report(),indent=2)+"\n"
    if args.write:
        file.write_text(text,encoding="utf8",newline="\n")
    if file.read_text(encoding="utf8")!=text:
        raise ValueError("Outdated profile certificates")
