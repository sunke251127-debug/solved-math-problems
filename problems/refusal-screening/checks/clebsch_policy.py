"""Generate the constructive half of B2=15. The lower bound uses no part of this search.
The resulting CSV is verified over all answers by clebsch_play.py.
"""
import csv,sys
from itertools import combinations
from pathlib import Path
from clebsch import E, R, label

L=(0,1,2,6,12,15)
K=tuple(i for i in R if i not in L)
N={v:{b for a,b in E if a==v} for v in R}
CSV=Path(__file__).resolve().parents[1]/'examples'/'第二批名单.csv'

def subsets(A):
    for n in range(len(A)+1):yield from combinations(A,n)

def choose_edges(constraints,edges,budget):
    # For each possible set T of remaining cores, there must be some start v
    # with at least q purchased edges in T not leaving v.
    clauses=[]
    for candidates,F in constraints:
        options=[]
        for v,q in candidates:
            mask=sum(1<<j for j,e in enumerate(edges) if e in F and e[0]!=v)
            if mask.bit_count()>=q:options.append((mask,q))
        if not options:return None
        clauses.append(options)
    def search(paid,available,b):
        branch=None
        for clause in clauses:
            cover=0
            for mask,q in clause:
                need=q-(mask&paid).bit_count()
                if need<=0:break
                if b>=need and (available&mask).bit_count()>=need:cover|=mask&available
            else:
                if not cover:return None
                if branch is None or cover.bit_count()<branch.bit_count():branch=cover
        if branch is None:return paid
        while branch:
            i=branch&-branch
            branch^=i;available^=i
            result=search(paid|i,available,b-1)
            if result is not None:return result
        return None
    paid=search(0,(1<<len(edges))-1,budget)
    if paid is not None:return [e for j,e in enumerate(edges) if paid>>j&1]

def second_list(yes):
    X=set(yes)
    pool=X.union(L)
    sets=[X.union(D) for D in subsets(L) if len(X)+len(D)>=4]
    for n in range(5,-1,-1):
        for W in combinations(L[1:],n):
            A=X.union(W)
            edges=[e for e in E if e[0] in pool and e[1] in A]
            b=5-n
            table=[]
            for T in sets:
                goal=len(T)-3
                candidates=[]
                for v in sorted(T):
                    q=max(0,goal+1-len(N[v]&T),goal-len(N[v]&T&A))
                    if q==0:break
                    if q<=b:candidates.append((v,q))
                else:
                    if not candidates:break
                    F={e for e in edges if e[0] in T and e[1] in T}
                    if not any(sum(e[0]!=v for e in F)>=q for v,q in candidates):break
                    table.append((candidates,F))
            else:
                selected=choose_edges(table,edges,b)
                if selected is not None:return list(W)+[16+E.index(e) for e in selected]
    raise RuntimeError(yes)

def write(path):
    with path.open('w',encoding='utf-8-sig',newline='') as f:
        # The repository tracks CSV files with LF, including this table.
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['序号','首批十人回答（是为1）','首批拒绝者','第二批询问','第二批人数'])
        for i in range(1024):
            bits=format(i,'010b')
            Y=[j for j,t in zip(K,bits) if t=='1']
            B=second_list(Y)
            assert len(B)<=5
            w.writerow([i,'s'+bits,' '.join(label(j) for j in K if j not in Y),
                ' '.join(label(j) for j in B),len(B)])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    if sys.argv[1:]==['--build']:write(CSV)
    else:
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'replica.csv'
            write(path)
            assert CSV.read_bytes()==path.read_bytes()
    print('Two batches: first',K,'second table reconstructed for 1024 first answers.')
