"""Adaptive recognition of order-ten trees.

Identical costs for questions, a uniform prior on weighted trees, and exact
integer arithmetic. For the optional strategy counts the trees are reduced:
no constant question, no further query after identification and one subtree
for each observed answer. Two choices of a size are different questions even
when their answer partitions happen to coincide.
"""
import argparse
from collections import Counter
from functools import cache
import json
from math import prod
from pathlib import Path


DATA=Path(__file__).resolve().parents[1]/'data'
SOURCE=json.loads((DATA/'cuts10.json').read_text('utf8'))['trees']
assert [r['tree'] for r in SOURCE]==list(range(1,33))
ROWS=[{int(k):v for k,v in t['terminal_sides'].items()} for t in SOURCE]
FULL=(1<<32)-1
ALL=sorted(set().union(*(r.keys() for r in ROWS)))
HIDDEN=[20,46,55,59,72,81]


def answer(i,m):
    return ROWS[i].get(m,0)


@cache
def partition(m):
    shift=16 if m==2 else 0
    cols=[0]*4
    for i in range(32):
        v=answer(i,m)-shift
        assert 0<=v<4
        cols[v]|=1<<i
    return tuple(cols)


def split(bits,m):
    return tuple(bits&col for col in partition(m))


def choices(bits,cols):
    for m in cols:
        rows=split(bits,m)
        if bits not in rows:
            yield m,rows


class Solver:
    def __init__(self,ban):
        self.cols=[m for m in ALL if m not in ban]
        self.table={0:(0,0)}
        self.compute(FULL)
        self.states=sorted(self.table,key=lambda bits:(-bits.bit_count(),bits))

    def compute(self,bits):
        if bits in self.table:
            return self.table[bits]
        if bits.bit_count()<=1:
            value=(0,0)
        else:
            scores=[self.step(bits,rows) for m,rows in choices(bits,self.cols)]
            value=tuple(map(min,zip(*scores)))
            assert len(value)==2
        self.table[bits]=value
        return value

    def step(self,bits,rows):
        cost,depth=zip(*(self.compute(r) for r in rows))
        return bits.bit_count()+sum(cost),1+max(depth)

    def roots(self):
        return {m:self.step(FULL,rows) for m,rows in choices(FULL,self.cols)}

    def firsts(self):
        return [m for m,(_,h) in self.roots().items() if h==self.table[FULL][1]]

    @cache
    def count(self,bits,h,price):
        if bits.bit_count()<=1:
            return 1
        if h<self.table[bits][1]:
            return 0
        total=0
        for m,rows in choices(bits,self.cols):
            if price and self.step(bits,rows)[0]!=self.table[bits][0]:
                continue
            total+=prod(self.count(r,h-1,price) for r in rows)
        return total

    def plan(self,bits=FULL,h=5,root=None,price=False):
        if bits.bit_count()==1:
            return bits.bit_length()    # printed tree indices start at one
        assert h>0
        options=[]
        for m,rows in choices(bits,self.cols):
            if root is not None and root!=m:
                continue
            w,d=self.step(bits,rows)
            if d>h:
                continue
            if price and (w!=self.table[bits][0] or any(not self.count(r,h-1,True) for r in rows)):
                continue
            options.append((w,d,m,rows))
        w,d,m,rows=min(options)
        base=16 if m==2 else 0
        return [m,{base+i:self.plan(r,h-1,price=price) for i,r in enumerate(rows) if r}]


def interpret(plan,i):
    path=[]
    while not isinstance(plan,int):
        m,exits=plan
        path.append(m)
        plan=exits[answer(i,m)]
    assert plan==i+1
    return path


def report(ban):
    s=Solver(ban)
    w,h=s.table[FULL]
    plan=s.plan(price=True)
    paths=[interpret(plan,i) for i in range(32)]
    assert h==max(map(len,paths)) and w==sum(map(len,paths))
    exact=s.count(FULL,h,True)
    assert exact>0
    roots={m:dict(sum=x,worst=y) for m,(x,y) in s.roots().items()}
    assert [m for m,r in roots.items() if r['sum']==w]==[64]
    print(ban,'states',len(s.states),'sum',w,'depth',h,'first',s.firsts())
    return dict(ban=ban,states=len(s.states),sum=w,worst=h,first=s.firsts(),
                minimax_plans=s.count(FULL,h,False),simultaneous_plans=exact,
                by_first=roots,example=plan,cost_histogram=dict(sorted(Counter(map(len,paths)).items())))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    cfg=p.parse_args()
    result=[report(b) for b in [[],[2],HIDDEN,[2]+HIDDEN]]
    dest=DATA/'adaptive10.json'
    content=json.dumps(result,indent=2)+'\n'
    if cfg.write:
        dest.write_text(content,encoding='utf8',newline='\n')
    assert dest.read_text('utf8')==content


if __name__=='__main__':
    main()
