"""Block verification via Newton inequalities and a 2d order-ideal DP."""
from math import comb
from itertools import accumulate,combinations_with_replacement
import regular as R
from regular import poly,add,euler,scale
D=1416
def vertices(p,b,mark):
    if not mark:return [[1]]
    U=[0]+[1]*p
    W=U if b else [1]
    lst=[poly(W,poly(R.atom(p,i),add(R.atom(p,j),U))) for i in [0,D] for j in [0,D]]
    if b:lst.extend(poly(add(U,[1]),poly(R.atom(p,i),R.atom(p,j))) for i,j in [(0,0),(0,D),(D,D)])
    return lst
def basis(p,m,M):
    U=[0]+[1]*p
    UU=poly(U,U)
    a=[1]
    out=[]
    for j in range(m,-1,-1):
        out.append([0]*(j*p)+scale(a,comb(m,j)*M**j))
        a=poly(a,UU)
    return out[::-1]

def check(q,m,n):
    """Return first failing functional; None certifies every order ideal."""
    # q[j][i] for i<=j
    for t in range(n):
        if all(q[j][i][t]>=0 for j in range(m+1) for i in range(j+1)):continue
        dp=[0]*(2*m+1)
        for j in range(m,-1,-1):
            s=0;v=0
            for h in range(j,2*m+1):
                if h<=2*j:s+=q[j][h-j][t]
                v=min(v,s+dp[h])
                dp[h]=v
        if dp[-1]<0:return t
    return None
def test(p,m,M,alpha,odd=0,mark=False):
    r=2*m+odd
    a,b=alpha,100
    free=m-2*mark
    B=basis(p,free,M)
    gen=vertices(p,odd,mark)
    if not mark:
        G=poly([0]+[1]*p,[0]+[1]*p)[1:]
        T=scale(add(scale(G,a),scale(euler(G),b)),r)
        accum=None
        for i,W in enumerate(B):
            v=add(poly(T,W),scale(poly(G,euler(W)),-b))
            if accum is None:accum=v
            else:accum=add(accum,v)
            w=accum
            for _ in range(r+1):
                w=list(accumulate(w))
                if w[-1]<0:return ('Dend',i)
            if min(w)<0:return ('D',i,w.index(min(w)))
    data=[[R.data(p,r,poly(w,g)) for w in B] for g in gen]
    for u,v in combinations_with_replacement(range(len(gen)),2):
        q=[]
        for j in range(free+1):
            q.append([])
            for i in range(j+1):
                w=R.paired(data[u][i],data[v][j],r,p,a,b)
                if i!=j:
                    if u==v:w=scale(w,2)
                    else:w=add(w,R.paired(data[u][j],data[v][i],r,p,a,b))
                q[-1].append(w)
        n=len(q[0][0])
        t=check(q,free,n)
        if t!=None:return ('S' if t>=n//2 else 'LC',u,v,t%(n//2)+1)

def params(p):
    if p<14:
        return {5:(16,20,85),6:(12,14,85),7:(10,12,80),8:(10,12,70),9:(10,16,60),
                10:(10,16,45),11:(8,16,30),12:(8,10,10),13:(8,10,0)}[p]
    if p==14:return (6,10,0)
    if p<26:return (6,16,0)
    if p<=29:return (6,10,0)
    if p<40:return (4,10,0)
    if p<68:return (4,8,0)
    if p<100:return (4,6,0)
    return (3,6,0)
def runp(p):
    from range354 import start,CAP,init
    init()
    H,B,a=params(p)
    assert R.C==1000 and D==4*CAP and 2*H<=start(p)-2 and H>=3 and B>=4 and B%2==0
    # Split in chunks of even size rounded up from H, remainder in [H,2H].
    g=H+H%2
    for m in range(H,H+g):
        fail=test(p,m,708,a)
        if fail:return (p,"regular",m,fail)
    print("regular",p,H,flush=True)
    for m in [B,B+1]:
        bound=708+(1416+m-3)//(m-2)
        for odd in (0,1):
            fail=test(p,m,bound,a,odd,True)
            if fail:return (p,"marked",m,odd,fail)
    print("pass",p,H,B,a,flush=True)
def verify(p):
    try:
        x=runp(p)
        if x:print("FAIL",x,flush=True)
        return x
    except Exception:
        print("unexpected",p,flush=True)
        raise
def main(n=1):
    from range354 import CUTOFF
    from concurrent.futures import ProcessPoolExecutor
    import sys
    ps=list(range(5,CUTOFF))
    if len(sys.argv)>2:ps=list(map(int,sys.argv[2:]))
    if n>1:
        with ProcessPoolExecutor(max_workers=n) as pool:a=list(pool.map(verify,ps))
    else:a=list(map(verify,ps))
    if any(a):raise AssertionError([v for v in a if v])
    print("PASS blocks",len(ps))
if __name__=="__main__":
    import sys
    if not __debug__:raise SystemExit('use assertions')
    main(int(sys.argv[1]) if len(sys.argv)>1 else 1)
