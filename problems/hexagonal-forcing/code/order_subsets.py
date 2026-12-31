"""Optimal fixed tests for any subset of the 16 orders permitting recovery.

Each obstruction comes with pairs of rows in the Lean output. Each success
comes with one fixed list of indices. The order given at decoding need not
have been available when choosing the indices.
"""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from canopy_tests import orders,rows,edges

file=Path(__file__).resolve().parents[1]/'data/order_subsets.json'
all_orders=(1<<len(orders))-1
universal=[2,20,24,29,37,46,59,72]


def listed(mask):
    return tuple(k for i,k in enumerate(orders) if mask>>i&1)


def number(seq):
    return sum(1<<orders.index(k) for k in set(seq))


def smaller(sets):
    result=[]
    for s in sorted(sets,key=lambda t:(len(t),sorted(t))):
        if not any(e<=s for e in result):
            result.append(s)
    return result


def hit(es,d):
    """Return a transversal of size at most d or None."""
    if not es:return ()
    if d==0:return None
    for m in sorted(es[0]):
        t=hit([s for s in es[1:] if m not in s],d-1)
        if t is not None:return (m,)+t
    return None


@lru_cache(None)
def local(k,n):
    if k==n:return smaller(edges([rows(k)]))
    from collections import Counter
    a,b=([Counter(r[-1]) for r in rows(o)] for o in (k,n))
    return smaller({frozenset(m for m in x.keys()|y.keys() if x[m]!=y[m])
                    for x in a for y in b})


def clauses(known,ks):
    parts=[local(k,k) for k in ks]
    if not known:parts.extend(local(k,n) for k,n in combinations(ks,2))
    return smaller(set().union(*parts))


def boundary(known):
    @lru_cache(None)
    def reduced(mask):
        return clauses(known,listed(mask))
    @lru_cache(None)
    def try_at(mask,d):
        return hit(reduced(mask),d)
    def layer(d):
        # Maximal subsets not already excluded by a smaller obstruction.
        choices=[all_orders]
        bad=[]
        good={}
        while True:
            m=next((x for x in choices if x not in good),None)
            if m is None:break
            ans=try_at(m,d)
            if ans is not None:
                good[m]=sorted(ans)
                continue
            for i in range(len(orders)):
                t=m&~(1<<i)
                if t!=m and try_at(t,d) is None:m=t
            bad.append(m)
            other=[x for x in choices if (x&m)!=m]
            more={x^(1<<i) for x in choices if (x&m)==m
                  for i in range(len(orders)) if m>>i&1}
            for x in sorted(more,key=lambda s:(-s.bit_count(),s)):
                if not any(x&y==x for y in other):other.append(x)
            choices=other
        bad=sorted(map(listed,bad),key=lambda u:(len(u),u))
        good=sorted((listed(x),t) for x,t in good.items())
        return dict(budget=d,obstructions=bad,menus=good)
    return [layer(d) for d in range(8)]


def cover(known,ks,d):
    """Shrink a negative certificate. This is only a search optimization."""
    es=clauses(known,ks)
    for x in es[::-1]:
        v=[e for e in es if e!=x]
        if hit(v,d) is None:es=v
    assert hit(es,d) is None
    return es


def table():
    return {mode:boundary(mode=='labelled') for mode in ('labelled','unknown')}


def solve(layers,ks):
    # The lower witness, when nonempty, is an obstruction one below the answer.
    last=None
    for u in layers:
        w=next((s for s in u['obstructions'] if set(s)<=ks),None)
        ans=next((p for s,p in u['menus'] if ks<=set(s)),None)
        assert (w is None)!=(ans is None)
        if ans is not None:
            assert len(ans)==u['budget']
            return dict(minimum=len(ans),indices=ans,obstruction=last)
        last=w
    return dict(minimum=8,indices=universal,obstruction=last)


def check(layers,known):
    """Compare both monotone descriptions on all 65,536 subsets."""
    ks=listed(all_orders)
    assert all(x.intersection(universal) for x in clauses(known,ks))
    for u in layers:
        d=u['budget']
        no=[number(s) for s in u['obstructions']]
        yes=[number(s) for s,r in u['menus']]
        for s,r in u['menus']:
            assert len(r)<=d and all(e.intersection(r) for e in clauses(known,s))
        for s in u['obstructions']:
            assert hit(clauses(known,s),d) is None
        for L in (no,yes):
            assert all(x&y not in (x,y) for x,y in combinations(L,2))
        for m in range(all_orders+1):
            assert any(x&m==x for x in no)!=any(x&m==m for x in yes)
        print('labelled' if known else 'unknown',d,len(no),len(yes),
              max(x.bit_count() for x in no))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--orders',type=int,nargs='*',help='permitted orders')
    p.add_argument('--known',action='store_true',help='order supplied when decoding')
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    if a.orders is not None:
        if a.write:p.error('choose either --orders or --write')
        if not set(a.orders)<=set(orders):p.error('outside the recoverable range')
        d=json.loads(file.read_text('utf8'))['labelled' if a.known else 'unknown']
        print(json.dumps(solve(d,set(a.orders))))
        return
    d=table()
    for mode,v in d.items():check(v,mode=='labelled')
    s=json.dumps(d,indent=2)+'\n'
    if a.write:file.write_text(s,encoding='utf8',newline='\n')
    assert file.read_text('utf8')==s


if __name__=='__main__':
    main()
