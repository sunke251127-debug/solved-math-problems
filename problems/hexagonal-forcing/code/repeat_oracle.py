"""Integer certificates for arbitrary repetitions of a directed-side probe.

By default no external package is used. With --discover, ask SciPy for
alternative primal and dual witnesses. The MILP objective values are only
diagnostic. The exact lower bound follows from small integer loads, checked
both below and separately in Lean, and holds at every distance.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from triple_oracle import ALL, DATA, LABEL, LABELS, MENUS, answer


# One-based indices as in the papers and data/books10.json.
EVEN_BLOCK=[(3,5),(8,16),(14,17)]
# Case, menu, capacity, even-block multiplicity, dual loads, base tests.
CERTIFICATES=[
    ("Whole",0,8,3,
     [[12,29,6],[3,5,3],[12,30,1],[15,29,2],[8,16,5],[14,27,2],[11,31,3],[12,32,1],[14,17,3],[15,28,2],[21,28,4],[25,31,4],[27,28,2]],
     [[2,51,55,64,68,81],[2,29,42,51,55,59,64,68,72,81],[2,2,24,37,42,51,55,55,59,64,68,68,72,81,81],[2,2,24,29,37,42,46,51,55,55,59,59,64,68,68,72,72,81,81]]),
    ("Private",1,1,0,
     [[3,8],[4,17],[12,26],[13,29],[12,30],[5,8],[17,23],[11,31]],
     [[24,37,42,55,59,68,72,81]]),
    ("Short",2,2,1,
     [[12,29,2],[3,5],[8,16],[14,27,2],[17,23],[11,31],[14,17],[15,28,2],[25,31]],
     [[2,7,29,42,51,64,68],[2,7,16,24,29,33,37,42,51,51,64,68]]),
    ("Severe",3,1,0,
     [[3,8],[4,17],[12,26],[13,29],[5,8],[14,27],[17,23],[11,31],[30,32]],
     [[7,16,29,33,37,42,51,64,68]]),
    ("Fork",0,2,0,
     [[12,29,1],[15,28,1],[17,32,2],[21,28,1],[24,27,1],[27,29,1]],
     [[29,37,51,59],[7,29,37,51,59,72,81]]),
    ("ForkPrivate",1,2,0,
     [[12,29,1],[15,28,1],[17,32,2],[21,28,1],[24,27,1],[27,29,1]],
     [[29,37,51,59],[7,29,37,51,59,72,81]]),
    ("ForkShort",2,1,0,
     [[14,27],[15,28],[27,29],[30,32]],
     [[24,37,51,64]]),
    ("ForkSevere",3,1,0,
     [[14,27],[15,28],[27,29],[30,32]],
     [[24,37,51,64]]),
]


def length(case,d):
    return {"Whole":19*(d//4)+(0,6,10,15)[d%4],
            "Private":8*d, "Short":6*d+d%2, "Severe":9*d,
            "Fork":(7*d+1)//2,"ForkPrivate":(7*d+1)//2,
            "ForkShort":4*d,"ForkSevere":4*d}[case]


def columns(case,menu):
    target=LABEL if case.startswith("Fork") else LABELS
    cols=[m for m in ALL if m not in MENUS[menu]]
    matrix={(i+1,j+1):tuple(int(answer(i,m)!=answer(j,m)) for m in cols)
            for i,j in combinations(range(32),2) if target[i]!=target[j]}
    return cols,matrix


def audit(case,menu,k,r,D,L):
    cols,M=columns(case,menu)
    loads=Counter()
    for i,j,*weight in D:
        assert (i,j) in M
        loads[i,j]+=weight[0] if weight else 1
    assert min(loads.values())>0
    mass=sum(loads.values())
    pressure=[sum(z*M[b][i] for b,z in loads.items()) for i in range(len(cols))]
    assert max(pressure)<=k
    if r:
        for b in EVEN_BLOCK:
            assert loads[b]>=r
        for i in range(len(cols)):
            assert sum(M[b][i] for b in EVEN_BLOCK)%2==0
    witness=[]
    for d,test in enumerate(L,1):
        assert set(test)<=set(cols)
        costs=Counter(test)
        histogram=Counter(sum(costs[m]*v for m,v in zip(cols,row)) for row in M.values())
        assert min(histogram)==d
        assert length(case,d)==len(test)
        witness.append(dict(distance=d,tests=test,histogram=dict(sorted(histogram.items()))))
    # The ceiling and the claimed integer formula both translate by the
    # same integer every four steps. Four residues therefore suffice.
    assert 4%len(L)==0 and (4*mass)%k==0
    for d in range(4):
        assert length(case,d)==(mass*d+r*(d%2)+k-1)//k
        assert length(case,d+4)==length(case,d)+4*mass//k
        q,s=divmod(d,len(L))
        assert length(case,d)==q*len(L[-1])+(len(L[s-1]) if s else 0)
    assert 4*len(L[-1])*k==len(L)*4*mass
    print(case,"dual",mass,k,"parity",r,"lengths",[length(case,d) for d in range(1,9)])
    return dict(case=case,hidden=MENUS[menu],columns=cols,loads=[[i,j,z] for (i,j),z in loads.items()],
                pressure=pressure,capacity=k,mass=mass,even=EVEN_BLOCK if r else [],
                multiplicity=r,primal=witness)


def discover(case,menu,k,r,D,L):
    import os
    for key in ["OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"]:
        os.environ[key]="1"
    from scipy.optimize import milp,linprog,LinearConstraint,Bounds
    import numpy as np
    cols,M=columns(case,menu)
    A=np.array(list(M.values()))
    u,v=np.ones(len(cols)),np.ones(len(M))
    relaxed=linprog(u,-A,-v,method="highs")
    print(case,"relaxation",relaxed.fun)
    for d in range(1,len(L)+1):
        sol=milp(u,integrality=u,constraints=LinearConstraint(A,d,np.inf))
        tests=[m for m,x in zip(cols,sol.x) for _ in range(round(x))]
        assert len(tests)==length(case,d)
        print("test",d,tests)
    base=np.array([r if b in EVEN_BLOCK else 0 for b in M])
    ans=milp(-v,integrality=v,bounds=Bounds(base,np.inf),
             constraints=LinearConstraint(A.T,0,k))
    w=[(b,round(z)) for b,z in zip(M,ans.x) if z>0.5]
    print("loads",w)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    p.add_argument("--discover",action="store_true")
    args=p.parse_args()
    file=DATA/"repeat_oracle.json"
    text=json.dumps([audit(*q) for q in CERTIFICATES],indent=2)+"\n"
    if args.write:
        file.write_text(text,encoding="utf8",newline="\n")
    if file.read_text(encoding="utf8")!=text:
        raise ValueError("Outdated repetition certificates")
    if args.discover:
        for q in CERTIFICATES:
            discover(*q)
