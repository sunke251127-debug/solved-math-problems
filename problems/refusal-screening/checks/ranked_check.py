"""Check the ranked-instance reduction independently of the cut calculation.

Python >=3.10, no libraries. Includes brute-force optimal weighted assignments
with supervisors, all refusal sets on the nine-person crossing example,
and both sides of every pivotal witness in the 91-person example.
"""
from collections import Counter
from itertools import combinations,product
from random import Random
from ranked_flow import example,solve
from layers import Layers,crossing


def all_sets(S):
    return (set(q) for i in range(len(S)+1) for q in combinations(S,i))


def feasible_plans(data,after):
    names=data['first_and_current']
    caps=dict(data['supervisor_limits'])
    caps[data['new_place']]+=int(after)
    owner=data['project_owner']
    for accept in all_sets(names):
        picked=[opts[0 if x in accept else 1] for x,opts in names.items()]
        if len(set(picked))!=len(picked):continue
        count=Counter(owner[p] for p in picked)
        if all(count[c]<=quota for c,quota in caps.items()):yield accept


def nine():
    data=example(2,1,0)
    g=Layers(crossing(2,1,0))
    assert len(data['first_and_current'])==g.n==9
    plans=list(feasible_plans(data,True))
    assert list(feasible_plans(data,False))==[set()]
    assert all(len(S)<=3 for S in plans)
    assert {frozenset(S) for S in plans if len(S)==3}=={
            frozenset(g.names[i] for i in e) for e in g.routes}
    states=Counter()
    for N in all_sets(g.names):
        score,M=solve(data,N)
        assert score==max(len(S) for S in plans if not S&N)
        assert (score==3)==any(not N.intersection(g.names[i] for i in e) for e in g.routes)
        states[score]+=1
    assert sum(states.values())==512
    assert solve(data,{'c01','b01_02_01','a02'})[0]<3
    assert solve(data,{'c01','a02'})[0]==3
    print('Nine-person refusal sets',sorted(states.items()))


def synthetic():
    data=example()
    g=Layers(crossing(extra=7))
    t,T,p,N,path=g.audit()
    assert set(data['first_and_current'])==set(g.names)
    assert (len(g.names),len(data['project_owner']),len(data['supervisor_limits']))==(91,104,37)
    assert solve(data,after=False)[0]==0
    assert solve(data)[0]==3
    states=Counter()
    for i,x in enumerate(g.names):
        no={g.names[j] for j in N[i]}
        yes=no-{x}
        before=solve(data,no)[0]
        after,A=solve(data,yes)
        assert before<=2 and after==3 and A[x]==data['first_and_current'][x][0]
        present={j for j,v in enumerate(g.names) if A[v]==data['first_and_current'][v][0]}
        assert tuple(sorted(present)) in g.routes
        assert x in no and len(no)==p[i]
        states[before,after]+=1
    print('91 people / 104 projects / 37 supervisors. Counterfactual pairs',sorted(states.items()))


def random_instances():
    # Additional examples need not be layered. Score can exceed three.
    rng=Random(311221)
    states=Counter()
    for case in range(80):
        n=rng.randint(2,8)
        names=[f's{i}' for i in range(n)]
        projects=[f'p{i}' for i in range(n+3)]
        supervisors=['X','Y','Z']
        P={p:rng.choice(supervisors) for p in projects}
        S={x:[rng.choice([u for u in projects if u!=p]),p]
                for x,p in zip(names,projects)}
        used=Counter(P[p] for p in projects[:n])
        C={x:used[x]+rng.randrange(2) for x in supervisors}
        data={'supervisor_limits':C,'project_owner':P,'new_place':rng.choice(supervisors),
              'first_and_current':S}
        for after in [True,False]:
            plans=list(feasible_plans(data,after))
            for _ in range(5):
                N={y for y in names if rng.randrange(4)==0}
                score,_=solve(data,N,after)
                assert score==max(len(S) for S in plans if not S&N)
                states[score]+=1
    print('Extra two-choice checks versus brute force',sum(states.values()),sorted(states.items()))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    nine()
    synthetic()
    random_instances()
    print('Weighted matching checks passed')
