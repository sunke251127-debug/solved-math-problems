"""All inclusion-minimal fixed tests, and all minimal obstructions.

Use --ban 2 20 46 55 59 72 81 to ask for all shortest tests after losses.
The default mode checks data/decks10.json against all 496 pairs of trees.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from adaptive10 import DATA, ROWS, ALL, answer


def minimal(items):
    out=[]
    for x in sorted(set(items),key=lambda i:(i.bit_count(),i)):
        if not any(y&x==y for y in out):
            out.append(x)
    return tuple(sorted(out))


def bits(a):
    for i in range(len(ALL)):
        if a>>i&1:
            yield 1<<i


def subset(x):
    return [m for j,m in enumerate(ALL) if x>>j&1]


def pos(a):
    return ALL[a.bit_length()-1]


def dual(fail):
    win=(0,)
    for f in sorted(fail,key=int.bit_count):
        win=minimal(x|k for x in win for k in bits(f))
    return win


def spare(fail):
    return minimal(x^k for x in fail for k in bits(x))


def census():
    pairs={}
    for i,j in combinations(range(len(ROWS)),2):
        x=sum(1<<t for t,m in enumerate(ALL) if answer(i,m)!=answer(j,m))
        assert x
        pairs.setdefault(x,(i,j))
    fail=minimal(pairs)
    win=dual(fail)
    assert len(fail)==62 and len(win)==574
    return pairs,fail,win


def tally(lst):
    return dict(sorted(Counter(u.bit_count() for u in lst).items()))


def firsts(win,ban):
    out=[subset(x) for x in win if ban.isdisjoint(subset(x))]
    if not out:
        return []
    n=min(map(len,out))
    return [s for s in out if len(s)==n]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--ban',type=int,nargs='*')
    p.add_argument('--write',action='store_true')
    p.add_argument('--losses',type=int,choices=(0,1,2),default=0)
    a=p.parse_args()
    pairs,fail,win=census()
    if a.ban is not None or a.losses:
        ban=set(a.ban or [])
        for _ in range(a.losses):
            fail=spare(fail)
            win=dual(fail)
        print(json.dumps(dict(shortest=firsts(win,ban),
            obstructions=[subset(x) for x in fail if ban.issuperset(subset(x))])))
        return
    out=dict(alphabet=ALL,distinct_differences=len(pairs),unavailable=tally(fail),
        resolving=tally(win),blocks=[dict(positions=subset(f),
            witness=[x+1 for x in pairs[f]]) for f in fail],tests=list(map(subset,win)))
    for i in (1,2):
        fail=spare(fail)
        win=dual(fail)
        out[f'after_{i}_losses']=dict(unavailable=tally(fail),resolving=tally(win),
            blocks=list(map(subset,fail)),tests=list(map(subset,win)))
    path=DATA/'decks10.json'
    text=json.dumps(out,indent=2)+'\n'
    if a.write:
        path.write_text(text,encoding='utf8',newline='\n')
    assert path.read_text('utf8')==text
    print(len(pairs),'different pair supports',len(out['blocks']),'minimal obstructions',
          len(out['tests']),'minimal resolving sets')


if __name__=='__main__':
    main()
