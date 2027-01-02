"""Minimum fixed tests on actual weighted trees, both with and without order labels."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import lru_cache
import json
from lean_sections import atlas
from estuary_examples import live

orders=tuple(range(3,14))


@lru_cache(None)
def rows(k):
    return atlas() if k==10 else list(live(k).values())


@lru_cache(None)
def families(tag):
    if tag=='portable':
        return [rows(k) for k in orders]
    if tag=='blind':
        return [sum((rows(k) for k in orders),[])]
    return [rows(tag)]


def edges(L):
    d={}
    for group in L:
        values=[Counter(r[-1]) for r in group]
        items=sorted(set().union(*values))
        for i,j in combinations(range(len(values)),2):
            x=frozenset(m for m in items if values[i][m]!=values[j][m])
            assert x
            d.setdefault(x,(group[i][-1],group[j][-1]))
    return d


def solutions(red):
    """Branch on the first unhit set. Each minimum transversal has a branch."""
    best=set()
    size=None
    def step(es,T):
        nonlocal size
        if not es:
            if size is None or len(T)<size:
                best.clear()
                size=len(T)
            best.add(tuple(sorted(T)))
            return
        if size is not None and len(T)>=size:
            return
        for m in sorted(es[0]):
            step([s for s in es if m not in s],T+[m])
    step(red,[])
    return sorted(best)


def prune(red,sol):
    """Smaller necessary family for the Lean lower bound. Retain all optima."""
    n=len(sol[0])
    ok=set(sol)
    def bad(es,x):
        if not es:return tuple(sorted(x)) not in ok
        if len(x)==n:return False
        return any(bad([s for s in es if m not in s],x+[m]) for m in sorted(es[0]))
    for a in red[::-1]:
        t=[b for b in red if b!=a]
        if not bad(t,[]):red=t
    assert solutions(red)==sol
    return red


@lru_cache(None)
def table(tag):
    d=edges(families(tag))
    red=sorted([s for s in d if not any(t<s for t in d)],key=lambda s:(len(s),sorted(s)))
    sol=solutions(red)
    return d,red,sol


def run(tag):
    d,red,sol=table(tag)
    return dict(tag=tag,trees=sum(map(len,families(tag))),minimum=len(sol[0]),
                solutions=sol,distinctions=[sorted(z) for z in red])


def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    data=[run(t) for t in (*orders,'portable','blind')]
    for b in data:
        print(b['tag'],b['trees'],b['minimum'],len(b['solutions']))
    path=Path(__file__).resolve().parents[1]/'data/estuary_tests.json'
    text=json.dumps(data,indent=2)+'\n'
    if a.write:path.write_text(text,'utf8',newline='\n')
    assert path.read_text('utf8')==text


if __name__=='__main__':
    main()
