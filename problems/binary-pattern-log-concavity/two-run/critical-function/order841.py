"""Two marked positions with a common parameter, cap 841.
See 02-seventh.md for the convex constraint between vertices.
"""
from concurrent.futures import ProcessPoolExecutor
from itertools import accumulate,combinations_with_replacement
import sys
from params841 import CAP,CUTOFF,params,start,span,init
from order354 import basis,check
import regular as R
from regular import poly,euler,scale,add

D=4*CAP
AVERAGE=2*CAP

def special(p,case):
    if case==0:return [[1]]
    U=[0]+[1]*p
    if case==1:
        return [poly(R.atom(p,i),add(R.atom(p,j),U)) for i in [0,D] for j in [0,D]]
    assert case==2
    return [poly(add(U,[1]),R.atom(p,0)),poly(U,add(R.atom(p,D),U)),poly(add(U,[1]),R.atom(p,D))]

def condition(p,m,alpha,case,parts=None):
    odd=int(case==2)
    r=2*m+odd
    used=[0,2,1][case]
    free=m-used
    M=AVERAGE+(used*AVERAGE+free-1)//free
    basis_list=basis(p,free,M)
    a,b=alpha,100
    if case==0:
        U=[0]+[1]*p
        G=poly(U,[0]+[1]*span(p)) if p<110 else poly(U,U)[1:]
        T=scale(add(scale(G,a),scale(euler(G),b)),r)
        accum=[0]
        for i,W in enumerate(basis_list):
            v=add(poly(T,W),scale(poly(G,euler(W)),-b))
            accum=add(accum,v)
            w=accum
            for _ in range(r+1):
                w=list(accumulate(w))
                if w[-1]<0:return ('Dend',i)
            if min(w)<0:return ('D',i,w.index(min(w)))
    gen=special(p,case)
    data=[[R.data(p,r,poly(w,g)) for w in basis_list] for g in gen]
    def element(u,v,i,j):
        w=R.paired(data[u][i],data[v][j],r,p,a,b)
        if i!=j:
            if u==v:w=scale(w,2)
            else:w=add(w,R.paired(data[u][j],data[v][i],r,p,a,b))
        return w
    def verify(u,v):
        q=[]
        for j in range(free+1):
            q.append([])
            for i in range(j+1):
                w=element(u,v,i,j)
                if (u,v)==(0,3):
                    w=add(w,element(1,2,i,j))
                q[-1].append(w)
        n=len(q[0][0])
        t=check(q,free,n)
        if t!=None:return ('S' if t>=n//2 else 'LC',u,v,t%(n//2)+1)
    for u,v in combinations_with_replacement(range(len(gen)),2):
        if parts!=None and (u,v) not in parts:continue
        f=verify(u,v)
        if f:return f

def job(p):
    init()
    H,B,a=params(p)
    assert R.C==1000 and H>=3 and B>=4 and B%2==0 and 2*H<=start(p)-2
    assert -100<=a<=100 and (p<110 or a==0)
    for m in range(H,2*H+H%2):
        f=condition(p,m,a,0)
        if f:return p,"regular",m,f
    print("regular",p,H,flush=True)
    for case in (1,2):
        f=condition(p,B,a,case)
        if f:return p,"marked",B,case,f
    print("pass",p,H,B,a,flush=True)
def verify(p):
    ans=job(p)
    if ans:print("FAIL",ans,flush=True)
    return ans

if __name__=='__main__':
    if not __debug__:raise SystemExit("use assertions")
    args=sys.argv
    ps=list(map(int,args[2:])) if len(args)>2 else list(range(7,CUTOFF))
    with ProcessPoolExecutor(max_workers=int(args[1]) if len(args)>1 else 1) as pool:
        ans=[t for t in pool.map(verify,ps) if t]
    if ans:raise AssertionError(ans)
    print("PASS blocks at 841",len(ps))
