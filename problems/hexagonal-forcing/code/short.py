"""Local pieces of positive defect that could occur with total excess <= 6.
Independently enumerate the long-interface branch; never truncate a length-2
contact to a two-cell cap. The remaining double and triangle cases are explicit.
"""
from regions import placement
from lattice import *
from rimcheck import solve
import json,argparse

def all_shapes(z):
    W={((0,0),)}
    for i in range(z-1):
        W={canon(set(A)|{v}) for A in W for u in A for v in near(u)-set(A)}
    return {x for x in W if valid(set(x))}

def long_options(q,z):
    # The common terminal cell is at the origin. The two contact cells
    # sit on two consecutive sides, and force the ends of the cap.
    Q={(1,0),(0,1)}
    cap={(1,-1),(0,0),(-1,1)}
    banned=set().union(*map(near,cap),cap)
    pool={frozenset(Q)}
    for _ in range(z):
        pool={S|{v} for S in pool for u in S for v in near(u)-banned-S}
    for B in pool:
        for others in placement(set(B),q-1):
            S=set().union(*(a|{v} for v,_,a in others))
            if S&banned:continue
            W=B|S|cap
            if valid(W):yield canon(W)

def normal(q,z):
    if q==2:
        p=(0,0)
        yield canon({p}|{step(p,i) for i in (0,1,3,4)})
    elif q==3:
        S={(0,0),(1,0),(0,1)}
        U=set()
        for c in S:
            i=next(i for i in range(6) if {step(c,i),step(c,i+1)}==S-{c})
            U.update([step(c,i+3),step(c,i+4)])
        yield canon(S|U)
    else:
        for B in sorted(all_shapes(z)):
            for others in placement(set(B),q):
                S=set(B).union(*(a|{v} for v,_,a in others))
                assert len(S)==z+3*q
                if valid(S):yield canon(S)

def classify():
    allcases={}
    for q,z,D in [(2,0,2),(3,0,1),(4,2,2),(5,3,1),(7,6,1)]:
        if q>=4:
            long=set(long_options(q,z-2))
            print('q',q,'paired contacts of length two:',len(long))
            assert not long
        raw=sorted(set(normal(q,z)))
        result=[]
        for S in raw:
            h=solve(S,True)
            if h is None:continue
            P=Poset(S)
            assert P.dist()==h
            assert P.profile()['units']==[(q,z,q if q>2 else 0,int(q==2))]
            assert len(P.terminals)==q and all(len(P.inter[t])==2 for t in P.terminals)
            result.append(dict(shape=enc(S),s=len(P.sources),t=len(P.sinks),k=min(h),dist=h))
        print('q',q,'D',D,'raw',len(raw),'matched',len(result),'f',Counter(x['k'] for x in result))
        allcases[q]=dict(q=q,D=D,z=z,raw=len(raw),list=result)
    assert not allcases[3]['list']
    return allcases

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    path=ROOT/'data'/'short.json'
    txt=json.dumps(classify(),indent=2)+'\n'
    if args.write:path.write_text(txt,encoding='utf8')
    else:assert txt==path.read_text(encoding='utf8')
