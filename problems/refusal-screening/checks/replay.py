"""Exhaustive policy replay over fixed refusal sets, including unreachable dummy.
For each instance, reconstruct every reachable partial assignment from scratch.
"""
from instances import subdivision,certify_instance
from policies import Replies,one,front,two_simple,one_value,triples,one_set
from itertools import combinations
from pathlib import Path
from math import comb
import csv,json
OUT=Path(__file__).resolve().parent/'结果'
def run():
    OUT.mkdir(exist_ok=True)
    data=[]
    for r,d in [(1,2),(1,4),(2,2),(2,3),(2,6),(3,2),(3,3),(3,5),(4,2),(4,3)]:
        g=subdivision(r,d)
        if (r,d) in [(2,2),(4,2)]:
            (OUT/f'example_r{r}_d{d}.json').write_text(json.dumps(g.render(),indent=2)+'\n',encoding='utf-8')
        p,L=certify_instance(g)
        assert L==1+(r+1)*(d+2)
        X=g.private
        C=list(range(r+2))
        for n in [False,True]: assert triples(C,X,one_set(C,d,X,n),n)
        methods=[one,one,two_simple,front]
        worst=[0]*4
        rounds=[0]*4
        seen=0
        for k in range(r+1):
            for bad in combinations(range(g.n),k):
                seen+=1
                F=set(bad)
                for a,method in enumerate(methods):
                    tx=Replies(g,F)
                    if a==1: method(C,d,X,tx,r,True)
                    else: method(C,d,X,tx,r)
                    assert tx.score>=d+3,(r,d,bad,a,tx.score)
                    if a==1 and not bad: assert tx.score==L
                    worst[a]=max(worst[a],len(tx.asked))
                    rounds[a]=max(rounds[a],len(tx.batches))
        assert seen==sum(comb(g.n,k) for k in range(r+1))
        assert worst[:2]==[one_value(r,d)[0],one_value(r,d,True)[0]]
        assert worst[2:]==[r*d+1,r*d]
        assert rounds[-1]==(1 if r==1 else 2 if r<=3 else 3)
        row=[r,d,g.n,p,L,d+3,seen,*worst,rounds[-1]]
        print(row,flush=True)
        data.append(row)
    with (OUT/'replay.csv').open('w',newline='',encoding='utf-8') as h:
        w=csv.writer(h)
        w.writerow('r d n_actors_including_dummy prefixes L F worlds B1 B1_nominal simple_two optimal_three max_batches_for_opt'.split())
        w.writerows(data)
if __name__=='__main__': run()
