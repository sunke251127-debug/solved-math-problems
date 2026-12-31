"""Solve unrestricted games from scratch. Also compare the one-list criterion on
every possible relevant probe set for small instances. No use of the criterion in oracle.py.
"""
from instances import branches,subdivision,offline,certify_instance
from oracle import build
from policies import triples,one_value
from pathlib import Path
from itertools import combinations
from math import comb
import csv
OUT=Path(__file__).resolve().parent/'结果'

def run():
    table=[]
    for name,settings in [
        ('rows',[(1,1),(1,4),(2,2),(2,3),(2,4),(3,2),(3,3)]),
        ('ordered',[(1,2),(1,3),(2,2),(2,3)])]:
        for r,d in settings:
            rows=name=='rows'
            g=(branches if rows else subdivision)(r,d)
            p,L=certify_instance(g)
            opt,F=offline(g.graph,r)
            assert L==opt and F==(d if rows else d+3)
            for goal in ([0] if rows else [0,L]):
                least,fixed,clear,nodes,N=build(g.graph,r,F,goal)
                aq=least(0)
                n1=least(1)
                n2=least(2) if not rows else '-'
                assert aq==(r*(d-1) if rows else r*d)
                assert n1==(aq if rows else one_value(r,d,bool(goal))[0])
                if not rows and not goal: assert n2==r*d
                tot=works=0
                if not rows and len(nodes)<=16:
                    for size in range(len(nodes)+1):
                        for q in combinations(nodes,size):
                            value=fixed(q)
                            assert value==triples(list(range(r+2)),g.private,set(q),bool(goal)), (r,d,goal,q)
                            tot+=1
                            works+=int(value)
                    assert tot==2**len(nodes)
                row=[name,r,d,g.n,N,p,L,F,goal,aq,n1,n2,tot,works]
                table.append(row)
                print(row,flush=True)
                clear()
    OUT.mkdir(exist_ok=True)
    with (OUT/'exact.csv').open('w',newline='',encoding='utf-8') as fh:
        w=csv.writer(fh)
        w.writerow('graph r param n_with_dummy active_worlds prefixes L floor nominal A B1 B2 lists_compared winning_lists'.split())
        w.writerows(table)
if __name__=='__main__': run()
