"""Exhaustive equality certificate for rank 2. Uses Q=A and strict comparison
on edges whose endpoint degrees are not both h-1. Optional labels inside
a group of the same kind are ordered by their outside degrees. The kernel
is e plus its minimum witness. A vertex outside the kernel has a nonempty
trace on the witness, and the outside vertices form an independent set.
"""
from isp2 import H,K,check_by_degree,no_edge_exception,options,OUT,Q,comb,cache,csv
from itertools import product,combinations

def records(n,R):
    v=check_by_degree(n,R,0)
    if v is None or v[-1]<H(n):return
    for h in range(3,n+1):
        for d in range(1,min(h,R+1)):
            for D in range(d,min(h,R+1)):
                g=n-h+Q(1,d)+Q(1,D)
                cost=min(options(n,h,d,D,R,0),default=None)
                if cost is None or g<H(n)*cost or d==D==h-1:continue
                for c in range(max(0,d+D-h),d):
                    X=d-1-c;Y=D-1-c;Z=h-d-D+c
                    a=[0]*c+[1]*(X+Y)+[4]*Z
                    for rs in product(*([range(R-1)]*c+[range(R)]*(X+Y)+[range(1,R+1)]*Z)):
                        if any(rs[i]>rs[i+1] for i in range(h-3) if i+1 not in (c,c+X,c+X+Y)):continue
                        if any(r>n-1-d for r in rs[:c+X]) or any(r>n-1-D for r in rs[:c]+rs[c+X:c+X+Y]):continue
                        if g<H(n)*(Q(1,comb(h,2))+sum(w*K(h+r) for w,r in zip(a,rs))):continue
                        drop=2+n-h+c+sum(r==0 for r in rs[c:c+X+Y])
                        for l,p,q,sz in ((c,d,D,X),(c+X,D,d,Y)):
                            drop+=sum(min(n-p-1-r,n-h+q-1) for r in rs[:c]+rs[l:l+sz])
                        if drop<H(n)-H(n-1):continue
                        yield h,d,D,c,rs
def families(rs,lo=1):
    if not any(rs):
        yield ()
        return
    for v in range(lo,1<<len(rs)):
        if all(q or not(v>>i&1) for i,q in enumerate(rs)):
            for a in families(tuple(q-(v>>i&1) for i,q in enumerate(rs)),v):
                yield (v,)+a

def kernel(h,d,D,c,rs,R):
    rem=[R-r-(i<d-1)-(i<c or d-1<=i<d+D-2-c) for i,r in enumerate(rs)]
    u=sum(1<<i for i in range(2,d+1))
    v=sum(1<<i for i in range(2,c+2))+sum(1<<i for i in range(d+1,d+D-c))
    w=[u|2,v|1]+[int(u>>i&1)+2*int(v>>i&1) for i in range(2,h)]
    assert w[0].bit_count()==d and w[1].bit_count()==D
    pairs=list(combinations(range(2,h),2))
    def explore(start):
        yield tuple(w)
        for index in range(start,len(pairs)):
            x,y=pairs[index]
            if rem[x-2] and rem[y-2]:
                rem[x-2]-=1;rem[y-2]-=1
                w[x]|=1<<y;w[y]|=1<<x
                yield from explore(index+1)
                w[x]^=1<<y;w[y]^=1<<x
                rem[x-2]+=1;rem[y-2]+=1
    yield from explore(0)

def checkgraph(n,h,W):
    v=len(W)
    # Each edge uv forces a cover containing all its other neighbours
    # and one end of every remaining edge.
    val=v
    for i,row in enumerate(W):
        new=row&~((1<<(i+1))-1)
        while new:
            q=new&-new;new-=q
            ends=(1<<i)|q
            banned=row|W[q.bit_length()-1]
            assert banned&ends==ends
            width=banned.bit_count()
            if width>n:return -1
            rem=((1<<h)-1)&~banned
            add=0
            while rem:
                a=rem&-rem;rem-=a
                nb=W[a.bit_length()-1]&~banned
                if nb:
                    b=nb&-nb;rem&=~b;banned|=a|b;add+=1
                    if width+add>n:return -1
            val+=n-width-add
    if val<H(n):return -1
    total=v
    # Exact size by branching on an uncovered edge.
    for i,row in enumerate(W):
        new=row&~((1<<(i+1))-1)
        while new:
            q=new&-new;new-=q
            banned=row|W[q.bit_length()-1]
            width=banned.bit_count()
            rem=((1<<h)-1)&~banned
            @cache
            def cov(excluded):
                left=rem&~excluded
                while left:
                    a=left&-left;left-=a
                    nb=W[a.bit_length()-1]&~(banned|excluded)
                    if nb:return 1+min(cov(excluded|a),cov(excluded|(nb&-nb)))
                return 0
            t=n-width-cov(0)
            cov.cache_clear()
            if t<0:return -1
            total+=t
    return total

def scan(n,R):
    nr=nv=ng=0
    hit=set()
    for h,d,D,c,rs in records(n,R):
        nr+=1
        assert h<=6 and n<=9
        pat=[w for w in kernel(h,d,D,c,rs,R)]
        for a in families(rs):
            nv+=1
            E=tuple(4*i for i in a)
            M=max(x.bit_count() for x in E) if E else 0
            if M>R:continue
            ext=tuple(sum(1<<(j+h) for j,x in enumerate(E) if x>>i&1) for i in range(h))
            for w in pat:
                W=tuple(x|y for x,y in zip(w,ext))+E
                if max(x.bit_count() for x in W)!=R:continue
                ng+=1
                score=checkgraph(n,h,W)
                assert score<=H(n)
                if score==H(n):hit.add(W)
    return (nr,nv,ng,hit)


def pattern(W):
    todo=set(range(len(W)))
    t=[]
    while todo:
        queue=[todo.pop()]
        sizes=[]
        while queue:
            v=queue.pop()
            sizes.append(W[v].bit_count())
            X={x for x in todo if (W[v]>>x)&1}
            todo-=X;queue.extend(X)
        t.append({(1,1):'K2',(1,1,2):'P3',(1,1,2,2):'P4',(2,2,2,2,2):'C5'}[tuple(sorted(sizes))])
    return '+'.join(sorted(t))

def run():
    OUT.mkdir(exist_ok=True)
    high=0;rows=[];hits=set()
    # For a non-complete extremal graph some unsaturated edge must have
    # g_e >= H*L_e. Test whether any such edge can exist.
    for n in range(13,400):
        assert no_edge_exception(n,0),n
        high+=1
    for n in range(4,13):
        for R in range(1,n):
            a,b,c,graphs=scan(n,R)
            kinds=sorted(set(pattern(W) for W in graphs))
            hits.update((n,k) for k in kinds)
            rows.append((n,R,a,b,c,len(graphs),'/'.join(kinds)))
    assert hits=={(4,'P4'),(4,'K2+K2'),(4,'K2+K2+K2'),(4,'K2+P3'),(4,'P3+P3'),(5,'P3+P3'),(5,'C5')},hits
    for n,R,a,b,c,z,kinds in rows:
        if a:print('rigidity',n,R,a,b,c,z,kinds,flush=True)
    with (OUT/'isp2_classes.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['n','R','degree_lists','traces','graphs_tested','labeled_hits','exceptions']);w.writerows(rows)
    print('rank-two rigidity',high,'large finite checks',len(rows),'small degree pairs',*[sum(r[i] for r in rows) for i in (2,3,4,5)])

if __name__=='__main__':run()
