"""Independent compatibility sums for the 13 extra order-ten catalogues.

Reuse the local geometric inventories, but never their compatibility
certificates, counts or representatives of congruence classes. Index
right-hand alternatives by the cells which block them. This check uses
no fixed bounding box. Lean supplies coverage and uniqueness.
"""
from collections import defaultdict
from functools import cache
from itertools import product
from nine_frames import centres, spec, turn, port
from lean_capes import stock, closed
from lean_aster import at_post, sides
from lean_trio import triples
from lean_lark import far as outer8
from lean_crest import far as outer6
from lean_wren import spec as eight

EXPECTED = {7:36187, 8:37115, 9:51199, 10:43512, 14:58635,
            15:7562, 16:74285, 17:6802, 18:124360, 19:107298,
            21:532, 22:180716, 23:17431}


def count(pools):
    """Count pairwise non-touching selections, one per pool."""
    if not all(pools):
        return 0
    # The largest set of alternatives is represented by bits in a single
    # integer. Other pools usually have only a few dozen elements.
    *small, large = sorted(pools,key=len)
    blocks = defaultdict(int)
    for i,row in enumerate(large):
        for cell in closed(row):
            blocks[cell] |= 1 << i
    def prepare(row):
        forbidden = 0
        for cell in row:
            forbidden |= blocks[cell]
        return set(row),set(closed(row)),forbidden
    total = 0
    for group in product(*[[prepare(r) for r in L] for L in small]):
        if any(not s.isdisjoint(t) for j,(s,_,_) in enumerate(group)
               for _,t,_ in group[:j]):
            continue
        union = 0
        for _,_,blocked in group:
            union |= blocked
        total += len(large) - union.bit_count()
    return total


@cache
def put(kind,j,k,label):
    if kind=='8':
        C,S = eight(j)[:2]
    elif kind=='3':
        C,L = triples(15 if label=='regular' else 17,j)[:2]
        S = [s for s,_,_ in L]
    else:
        C,S = spec(kind,j)[:2]
    site = S[k]
    exclusion = set(closed(set(C)-port(*site)))
    if label=='outside8':
        choices = outer8()
    elif label=='outside6':
        choices = outer6()
    else:
        choices = stock('6' if label=='regular' else label)
    return [x for y in choices if exclusion.isdisjoint(x:=turn(y,site))]


def row(a):
    if a==21:
        short = at_post(2,'A')[0]
        rest = [s[0] for s in sides()[1:]]
        return [count([[x],*rest]) for x in short]
    if a in (15,17,23):
        reg = a==15
        b = 15 if reg else 17
        labels = ['regular']*3 if reg else ['5' if a==17 else 'V','6','6']
        return [sum(count([put('3',j,u,x) for u,x in zip(t,labels)])
                    for t in triples(b,j)[3]) for j in range(len(centres(5 if reg else 6)))]
    kind = '8' if a in (10,19) else ('FS' if a in (7,8,14) else 'SF')
    q = {'FS':5,'SF':6,'8':8}[kind]
    l = ('P8' if a==7 else '6' if a in (8,14) else '5' if a in (9,10,16) else 'V')
    r = ('W' if a in (7,10,19) else 'outside8' if a in (8,9,18) else 'outside6')
    totals = []
    for j in range(len(centres(q))):
        pairs = eight(j)[3] if q==8 else spec(kind,j)[2]
        totals.append(sum(count([put(kind,j,u,l),put(kind,j,v,r)]) for u,v in pairs))
    return totals


def main():
    for a,n in EXPECTED.items():
        bins = row(a)
        print(a,bins,sum(bins),flush=True)
        if sum(bins)!=n:
            raise ValueError((a,n,sum(bins)))
        put.cache_clear()
    print('13 asymmetric families:',sum(EXPECTED.values()))


if __name__ == '__main__':
    main()
