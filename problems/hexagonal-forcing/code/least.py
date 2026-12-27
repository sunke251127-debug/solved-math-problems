"""Finite local inequalities for the minimum number of maximum independent
sets among the extremizers. All matrix tests use integers.
An assignment is viewed through the active bits of its terminals.
"""
from trees import *
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
def bits(mask):
    while mask:
        v=mask&-mask;mask^=v
        yield v

def subsets(S,k):
    for X in combinations(bits(S),k):yield sum(X)
def reduced(S):
    a=S
    while True:
        yield a
        if not a:break
        a=(a-1)&S

@lru_cache(None)
def compact(X):
    q=len(X.ends)
    src=sum(1<<t for t in X.ends if X.sign[t].i%2)
    def pack(x):
        return sum(1<<i for i,t in enumerate(X.ends) if x>>t&1)
    hist=Counter();info={}
    for a,m in X.rows:
        active=pack(~(a^src))
        outside=pack(m)
        assert (active&~outside)==0
        hist[active]+=1
        score=m.bit_count()
        info[active,outside]=min(score,info.get((active,outside),q*10))
    return pack(src),hist,[(a,m,t) for (a,m),t in info.items()]

def legal(X,Z,lam,negative=0):
    # Marked set = Z (w=0) + negative (w=-1) + arbitrary subset W (w=1).
    q=len(X.ends);A=(1<<q)-1
    src,hist,info=compact(X)
    rest=A^Z^negative
    if (src&rest).bit_count()-(src&negative).bit_count()!=lam:return
    assert (rest&~src).bit_count()-(negative&~src).bit_count()==lam
    pool=rest if X.label!=0 else 0
    constraints={}
    for a,m,total in info:
        b=total-(m&(Z|negative)).bit_count()-(a&negative).bit_count()-lam
        if b<0:return
        mask=m&~a&pool
        if b==0:pool&=~mask
        elif b<mask.bit_count():constraints[mask]=min(constraints.get(mask,100),b)
    for W in reduced(pool):
        if all((W&u).bit_count()<=v for u,v in constraints.items()):yield W

def mat(A,x):
    a,b,c,d=A;i,j=x
    return a*i+b*j,c*i+d*j
def mm(A,B):
    a,b,c,d=A;i,j,k,l=B
    return a*i+b*k,a*j+b*l,c*i+d*k,c*j+d*l
M=(48,8,8,0);B=(8,2,2,0);D=mm(B,M)
L=(237,38,57,9)
E=(1,1)
@lru_cache(None)
def target(n,corner):
    a=E
    for _ in range(corner):a=mat(L,a)
    for _ in range(n):a=mat(D,a)
    return a

def outputs(hist,Z,W,parent,tight):
    h0,h1=mat(L,E)
    y0,y1=mat(M,(h0,h1))
    a=b=0
    for k,h in hist.items():
        out=k&parent
        left=k&Z&~parent
        t=(left&tight).bit_count()
        c=left.bit_count()-t
        u=(k&W).bit_count()
        a0=(Z&tight).bit_count()-t
        c0=(Z&~(tight|parent)).bit_count()-c
        u0=W.bit_count()-u
        val=h*pow(y0,a0)*pow(y1,t)*pow(56,c0)*pow(8,c)*pow(h0,u0)*pow(h1,u)
        if out:b+=val
        else:a+=val
    return a,b

def regular_check(label,d):
    size=q(label)
    s=2*d+6-size
    lam=size-3-d
    if s<0 or s>size:return
    tests=cases=bad=equal=0
    eqsets=Counter()
    for X in available(label,lam):
        src,hist,_=compact(X)
        for Z in subsets((1<<size)-1,s):
            for W0 in legal(X,Z,lam):
                # All selected unit-weight positions except possibly the
                # parent receive L*e. If t=1, treat that position as private.
                if not (W0|Z):continue
                cases+=1
                for p in bits(Z|W0):
                    W=W0&~p
                    for I in reduced(Z&~p):
                        nt=I.bit_count()+W.bit_count()
                        a,b=target(s//2,nt)
                        if p&W0:a,b=mat(M,(a,b))
                        a*=2**d;b*=2**d
                        u,v=outputs(hist,Z,W,p,I)
                        tests+=1
                        if u<a or u+v<a+b:
                            bad+=1
                            if bad<4:print('bad',label,d,X.number,hex(Z),hex(W0),hex(p),hex(I),(u,v),(a,b),flush=True)
                        if u==a and v==b:
                            equal+=1
                            assert (label==0 and d==0) or Z==0
                            eqsets[W0.bit_count()]+=1
    assert not bad
    print('check',label,d,'patterns',cases,'inequalities',tests,'equal',equal,'PASS',flush=True)
    return dict(patterns=cases,checks=tests,equal=equal,by_count=dict(sorted(eqsets.items())))

def point(A,B):return (A[0]*B[0],A[1]*B[1])
def negative_arm(Y,Z):
    a,b=Y;c,d=Z
    return (7*a*c+a*d+b*c+b*d,2*a*c)

@lru_cache(None)
def options(w,allowneg):
    # Root weight w. Input macros (X or Y) are either e or L e, with Y
    # then left-multiplied by M. Only one exceptional F may contribute.
    X=[E,mat(L,E)]
    Y=list(map(lambda v:mat(M,v),X))
    R=set()
    if w==1:
        for i in (0,1):
            R.add((X[i],i,0))
            for j in (0,1):R.add((point(X[i],X[j]),i+j,0))
        if allowneg:
            for i,j,k in product(range(2),repeat=3):
                R.add((point(negative_arm(Y[i],Y[j]),Y[k]),i+j+k,1))
    elif w==0:
        for i in (0,1):
            R.add((Y[i],i,0))
            for j in (0,1):R.add((point(Y[i],X[j]),i+j,0))
    elif w==-1:
        for i,j in product(range(2),repeat=2):R.add((point(Y[i],Y[j]),i+j,0))
    return tuple(sorted(R))

@lru_cache(None)
def bound(n,t,d):
    if n<0:
        assert n==-1
        X=mat((16,-64,-96,400),target(0,t))
        return (2**d)*sum(mat(M,X))
    return 256*(2**d)*sum(mat(M,target(n,t)))

def special_check(label,d):
    D0=defect(label);size=q(label)
    s=2*d+6-size-4*D0
    lam=size-3+2*D0-d
    cases=tests=bad=ties=0
    if s<0:return
    for X in available(label,lam):
        src,hist,info=compact(X)
        U=(1<<size)-1
        for e in range(1+s//2):
            for neg in subsets(U,e):
                for Z in subsets(U^neg,s-2*e):
                    for W in legal(X,Z,lam,neg):
                        cases+=1
                        sel=list(bits(Z|W|neg))
                        pool=[options(1 if i&W else 0 if i&Z else -1,d==2) for i in sel]
                        projection=Counter()
                        for k,n in hist.items():projection[tuple(int(bool(k&i)) for i in sel)]+=n
                        for config in product(*pool):
                            bonus=sum(v for _,_,v in config)
                            if d+bonus>3:continue
                            # sum over the local assignments at this region
                            total=0
                            for a,t in projection.items():
                                for bit,(pair,_,_) in zip(a,config):t*=pair[bit]
                                total+=t
                            t0=sum(j for _,j,_ in config)
                            need=bound((s-D0)//2+2*bonus,t0,d+bonus)
                            tests+=1
                            if total*256<=need:
                                if total*256<need:bad+=1
                                else:ties+=1
                                if bad+ties<5: print('problem',label,d,X.number,Z,W,neg,config,total*256,need,flush=True)
    assert bad==ties==0
    print('root',label,d,'patterns',cases,'tests',tests,'PASS',flush=True)
    return dict(patterns=cases,checks=tests,equal=ties)


def brief():
    small={}
    for label in (6,8,10,12):
        p=label//2
        pool=available(label,p)
        N=min(len(X.rows) for X in pool)
        assert N==(44 if p==3 else 2**(p+3))
        anchors=[]
        for X in pool:
            src,hist,info=compact(X)
            if label==6:assert src.bit_count()==3
            if len(X.rows)!=2**(p+3):continue
            V=[]
            for W in legal(X,0,p):
                if not W:continue
                if all(sum(h for a,h in hist.items() if a&i)==2**p for i in bits(W)) and \
                   all((a&W).bit_count()<=1 for a in hist):
                    V.append(W)
            if V:
                assert max(w.bit_count() for w in V)<=2
                anchors.append(dict(unit=X.number,terminal_indexes=X.ends,
                                    possible=sorted(V)))
        print('p',p,'standalone min',N,'admissible large units',len(anchors),flush=True)
        small[p]=dict(standalone=N,attach=anchors)
    assert all(compact(X)[0].bit_count()==3 for X in available(6,0))
    return small

def audit(write=False):
    out={}
    for label in (0,6,8,10,12):
        for d in range(dmin(label),4):
            v=regular_check(label,d)
            if v:out[f'{label or "F"}-{d}']=v
    for label in (2,4,5,7):
        for d in range(dmin(label),4):
            v=special_check(label,d)
            if v:out[f'{label}-{d}']=v
    print('checks',sum(v['checks'] for v in out.values()),flush=True)
    out['instances']=brief()
    dest=ROOT/'data'/'least.json'
    plain=json.dumps(out,indent=2)+'\n'
    if write:dest.write_text(plain,encoding='utf8')
    else:assert plain==dest.read_text(encoding='utf8')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--integral',action='store_true',
                        help='Use the integral basis in note 23')
    cfg=parser.parse_args()
    if cfg.integral:
        L=(12,2,3,0)
        assert D==tuple(16*x+32*y for x,y in zip((1,0,0,1),L))
        assert mm(L,L)==tuple(6*x+12*y for x,y in zip((1,0,0,1),L))
        print('Integral basis, W',mat(L,E),'Z',mat(M,mat(L,E)))
    audit(cfg.write)
