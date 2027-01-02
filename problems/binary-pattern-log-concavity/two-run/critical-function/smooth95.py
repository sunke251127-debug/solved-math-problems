"""Two-column comparison on 1 <= z <= 95. See 02-boundary.md."""
import regular as reg
from regular import block, add, scale, euler, poly, C, data, paired, single, tensor, marked, accumulate
from range95 import configure as configure_rows, CAP, start

def configure():
    configure_rows()
    reg.CAP=CAP
    reg.block.cache_clear()

def derivative(p,m,l,a,b):
    r=2*m
    U=[0]+[1]*p
    G=poly(U,U)[1:]
    W=block(p,m,l)
    v=add(scale(poly(G,W),a*r),
          add(scale(poly(euler(G),W),b*r),scale(poly(G,euler(W)),-b)))
    for _ in range(r+1):
        v=list(accumulate(v))
        assert v[-1]>=0,('derivative tail',p,m,l)
    assert min(v)>=0,('derivative',p,m,l)

def diag(p,m,odd,special,a,b):
    r=2*m+odd
    base=marked(p,odd) if special else [[1]]
    free=m-2 if special else m
    for l in range(free,-1,-1):
        entries=[data(p,r,poly(block(p,free,l),q)) for q in base]
        for i,j in reg.combinations_with_replacement(range(len(base)),2):
            x=paired(entries[i],entries[j],r,p,a,b)
            if min(x)<0:return (i,j,l,x.index(min(x))%(len(x)//2)+1)
    return None

BASE={
 3:(1,1,2),4:(49,1,1),5:(10,4,5),6:(7,3,4),7:(6,2,3),8:(6,1,2),9:(5,2,5),10:(5,1,4),
 **{p:(4,0,1) for p in range(11,20)},
 **{p:(3,0,1) for p in range(20,41)}
}
def probe(p):
    H,a,b=BASE[p]
    for m in range(max(2,H),max(2,H)+55):
        ans=diag(p,m,0,True,a,b) or diag(p,m,1,True,a,b)
        if not ans:
            print('found',p,m,flush=True)
            return m
        if m%6==0:print('trying',p,m,ans,flush=True)
    return None


def verify(p):
    assert p!=4
    configure()
    H,a,b=BASE[p]
    M={3:40,20:4}.get(p,H)
    R=start(p)
    assert 2*H<=R-2 and 0<=a<=b and 2<=M
    count=0
    for m in range(H,2*H):
        count+=tensor(p,m,0,False,a,b)
        for l in range(m+1):derivative(p,m,l,a,b)
    for odd in (0,1):
        count+=tensor(p,M,odd,True,a,b)
        print('marked',p,M,odd,count,flush=True)
    total=0
    for i in range(2,2*(H+M)):
        for e in (0,1):
            if not e and i>=2*H:continue
            total+=single(p,i,e,max(i,R-1),a,b,i>=R-1)
    print('verified',p,'tensor',count,'direct',total,flush=True)

if __name__=='__main__':
    from sys import argv
    if not __debug__:raise SystemExit('use assertions')
    for p in (map(int,argv[1:]) if len(argv)>1 else BASE):
        if p!=4:verify(p)
