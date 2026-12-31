"""Independent equality check in the rank-two theorem.
Seeds by integer dynamic programming. Generation by successive refinement
of groups of external vertices. Computation by subsets of the kernel.
No import of the Fraction degree or graph generation code.
"""
import csv
from itertools import combinations,product,combinations_with_replacement
from math import lcm,comb
from functools import cache
from collections import Counter
from isp2_integer import value,check,OUT

@cache
def addrow(columns,k,degree):
    # Partition external points by current trace. At the new row select
    # an arbitrary number from each class, then introduce the new points.
    counts=Counter(columns)
    keys=sorted(counts)
    ans=[]
    for picked in product(*(range(counts[x]+1) for x in keys)):
        if sum(picked)>degree:continue
        a=[1<<k]*(degree-sum(picked))
        for old,i in zip(keys,picked):
            a.extend([old]*(counts[old]-i))
            a.extend([old|1<<k]*i)
        ans.append(tuple(sorted(a)))
    return tuple(ans)

def external(row):
    def step(i,columns):
        if i==len(row):
            yield columns
            return
        for new in addrow(columns,i+2,row[i]):
            yield from step(i+1,new)
    yield from step(0,())

def compatible(seed):
    n,R,h,d,D=seed
    A=value(n)
    # All quantities are integers. There is no Jensen step.
    scale=lcm(*(x*(x-1)*(x-2) for x in range(3,n+R+1)))
    capacity=(n-h)*scale+scale//d+scale//D-A*(scale//comb(h,2))
    if capacity<0:return
    charges=[A*(scale//((h+i)*(h+i-1)*(h+i-2))) for i in range(R+1)]
    for c in range(max(0,d+D-h),d):
        left=d-1-c;right=D-1-c;none=h-2-c-left-right
        blocks=[(0,R-2,c),(0,R-1,left),(0,R-1,right),(1,R,none)]
        for common,L,T,Z in product(*(combinations_with_replacement(range(lo,hi+1),q) for lo,hi,q in blocks)):
            if any(r>n-d-1 for r in common+L) or any(r>n-D-1 for r in common+T):continue
            if sum(charges[t] for t in L+T)+4*sum(charges[t] for t in Z)>capacity:continue
            rem=A-value(n-1)-2-(n-h)-c
            for H,J,points in [(d,D,L),(D,d,T)]:
                rem-=points.count(0)
                rem-=sum(min(n-H-1-r,n-h+J-1) for r in common+points)
            if rem<=0:
                yield c,common+L+T+Z

def internal(h,d,D,c):
    core=range(2,h)
    base=[3]+[1+(1<<x) for x in range(2,d+1)]
    base+=[2+(1<<x) for x in list(range(2,2+c))+list(range(d+1,d+D-c))]
    poss=[(1<<x)+(1<<y) for x,y in combinations(core,2)]
    for m in range(1<<len(poss)):
        edges=base+[x for j,x in enumerate(poss) if m>>j&1]
        deg=tuple(sum(e>>p&1 for e in edges) for p in core)
        # S comprises kernel vertices left outside the candidate cover.
        ind=[];one=[]
        for S in range(1,1<<h):
            un=[i for i,e in enumerate(edges) if S&e==e]
            if len(un)==0:ind.append(S)
            if len(un)==1:one.append((S,un[0]))
        yield tuple(edges),deg,ind,one

@cache
def configs(h,d,D,c):
    return list(internal(h,d,D,c))

def score(n,h,inside,ind,one,X):
    # If the exceptional edge is inside the kernel, exactly that edge
    # lies in S. External points meeting S are all forced into the cover.
    # If the edge joins S to external y, S is independent and y has just
    # one neighbour in S. All other points meeting S are forced.
    best=[-1]*len(inside)
    wt=[n-h+S.bit_count()-sum(1 for x in X if S&x) for S in range(1<<h)]
    for S,i in one:
        if wt[S]-2>best[i]:best[i]=wt[S]-2
    if min(best)<0:return -1
    num=h+len(X)+sum(best)
    for x in X:
        y=x
        while y:
            bit=y&-y;y-=bit
            t=max((wt[S]-1 for S in ind if x&S==bit),default=-1)
            if t<0:return -1
            num+=t
    return num

def apply(seed):
    n,R,h,d,D=seed
    data=[0,0,0,0]
    hits=set()
    for c,row in compatible(seed):
        data[0]+=1
        configs1=[]
        for inside,deg,ind,one in configs(h,d,D,c):
            high=max([D]+[p+r for p,r in zip(deg,row)])
            if high<=R:configs1.append((inside,ind,one,high))
        for X in external(row):
            data[1]+=1
            high2=max((x.bit_count() for x in X),default=0)
            for inside,ind,one,high in configs1:
                if max(high,high2)!=R:continue
                data[2]+=1
                z=score(n,h,inside,ind,one,X)
                assert z<=value(n)
                if z==value(n):
                    data[3]+=1
                    # Exact isomorphism identification by degree counts and components
                    es=list(inside)+[(1<<(h+i))+(1<<j) for i,x in enumerate(X) for j in range(h) if x>>j&1]
                    v=h+len(X)
                    vv=set(range(v))
                    names=[]
                    while vv:
                        comp=1<<vv.pop()
                        old=0
                        while old!=comp:
                            old=comp
                            for e in es:
                                if comp&e:comp|=e
                        vv={i for i in vv if not (comp>>i)&1}
                        a=tuple(sorted(sum(e>>i&1 for e in es) for i in range(v) if comp>>i&1))
                        names.append({(1,1):'K2',(1,1,2):'P3',(1,1,2,2):'P4',(2,2,2,2,2):'C5'}[a])
                    hits.add((n,'+'.join(sorted(names))))
        addrow.cache_clear()
    return data,hits

def run():
    OUT.mkdir(exist_ok=True)
    viable=[]
    scans=[check(n,0,viable) for n in range(4,400)]
    assert max(x[0] for x in viable)==9 and max(x[2] for x in viable)==6
    rows=[];hits=set()
    for seed in viable:
        rec,found=apply(seed)
        hits|=found;rows.append((*seed,*rec))
    assert hits=={(4,'P4'),(4,'K2+K2'),(4,'K2+K2+K2'),(4,'K2+P3'),(4,'P3+P3'),(5,'P3+P3'),(5,'C5')},hits
    with (OUT/'isp2_classes_second.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['n','R','h','d','D','degree_lists','traces','graphs_tested','labeled_hits']);w.writerows(rows)
    print('independent classification',len(viable),'seed types',sum(x[2] for x in scans),'local DPs')
    print('generated',*[sum(y[i] for y in rows) for i in (5,6,7,8)])
    print(sorted(hits))

if __name__=='__main__':run()
