"""Check the geometric and order data of the proof on an actual PM disk.
The perimeter computation includes all hole boundaries. Repeated exterior
faces are merged only when contiguous along the same boundary.
"""
from lattice import *
import json,argparse

def adj(S):return set().union(*(near(p) for p in S))-S
def edges(S):return sum(len(near(p)&S) for p in S)//2

def contours(S):
    # Directed boundary with the region on the right.
    stepout={}
    for p in sorted(S):
        pts=walk(p)
        for i,v in enumerate(pts):
            other=step(p,1-i)
            if other not in S:
                assert v not in stepout
                stepout[v]=pts[(i+1)%6],other
    per=len(stepout)
    rims=[]
    while stepout:
        a=min(stepout);v=a
        outside=[]
        while True:
            v,t=stepout.pop(v)
            outside.append(t)
            if v==a:break
        rims.append([p for i,p in enumerate(outside) if p!=outside[i-1]])
    holes=len(rims)-1
    assert per%2==0 and sum(map(len,rims))==per//2+3-3*holes
    assert all(all(w[i-1] in near(x) for i,x in enumerate(w)) for w in rims)
    return per,rims

def shell(B,lines,owner,ports):
    assert valid(B)
    # Each line entry is (number of contact cells, number of physical sides).
    j=len(lines)
    p,r=contours(B)
    assert len(r)==1 and p<=4*len(B)+2
    slots=r[0]
    for t,(l,s) in lines.items():
        occupied=[owner.get(u)==t for u in slots]
        assert sum(occupied)==s-l+1
        assert sum(a and not occupied[i-1] for i,a in enumerate(occupied))==1
    U=adj(B)-owner.keys()
    w=sum(u in U for u in slots)
    e=edges(U)
    assert set(slots)-owner.keys()==U and len(U)<=w
    assert w==p//2+3-sum(s-l+1 for l,s in lines.values())
    if j:assert e>=len(U)-j
    else:assert e>=len(U) or len(U)<w and e>=len(U)-1
    assert 3*len(U)-e<=2*w+j
    P=B|U
    per,rims=contours(P)
    holes=len(rims)-1
    s=sum(x[1] for x in lines.values())
    assert per==-p+6*len(U)-2*e+2*s
    chosen={}
    for a,R in enumerate(rims):
        for i,u in enumerate(R):
            v=R[(i+1)%len(R)]
            if u in owner and v in owner:
                assert owner[u]==owner[v]
                chosen.setdefault(owner[u],(a,i))
    assert ports<=chosen.keys()
    used=set()
    for t in sorted(ports):
        a,i=chosen[t]
        pair={(a,i),(a,(i+1)%len(rims[a]))}
        assert len(pair)==2 and pair.isdisjoint(used)
        used|=pair
    missed=0
    for t in sorted(ports):
        a,i=chosen[t];b=(a,(i+2)%len(rims[a]))
        if b in used:
            assert len(rims[a])==2
            missed+=1
        else:used.add(b)
    assert missed<=holes
    n=sum(map(len,rims))
    assert 3*len(ports)<=n+holes<=per//2+3<=2*len(B)+10-j
    return dict(b=len(B),l=sum(l for l,s in lines.values()),j=j,s=s,p=p,new_perimeter=per,
        w=w,U=len(U),e=e,holes=holes,turns=n,shortage=missed,repeated=w-len(U))

def terminal(P,t,parts,owner,contacts):
    C=P.inter[t]; G=adjacency(C); b=len(C)
    assert valid(C) and set(G)==P.blocks[t]
    assert all(n==P.g[v]&G.keys() for v,n in G.items())
    assert {v for x in C for v in walk(x)}==set(G)
    assert all(x in P.blocks[t] for v in G if black(v) for x in [P.mate[v]])
    H={v for v in G if black(v)==(t in P.sources)}
    assert 2*len(H)==len(G)
    n3=sum(len(G[v])==3 for v in H);n2=len(H)-n3
    times=Counter(v for p in C for v in walk(p))
    assert all(T in (1,2,3) for T in times.values())
    g=sum(times[v]==3 for v in H)
    assert g*2==sum(k==3 for k in times.values())
    assert n3==b-1 and 3*b==len(H)+n3+g and n2==b+2-g
    assert edges(C)==b+2*g-1
    out={v for v in G if P.g[v]-G.keys()}
    assert out<=H and all(len(G[u])==2 and any(len(G[v])==3 for v in G[u]) for u in out)
    assert any(p not in P.S for p in adj(C))
    for p in P.touch[t]:
        nr=near(p)&C
        assert len(nr) in (2,4)
        consecutive=[step(p,i) in nr for i in range(6)]
        assert sum(j and not consecutive[i-1] for i,j in enumerate(consecutive))==1
        assert len(set(walk(p))&G.keys())==len(nr)+1
    r=len(parts);d=len(P.touch[t])
    seen=set()
    for i in parts:
        F=contacts[i][t]
        assert len(components(F))==1
        # The physical common boundary is exactly one open path, even if it bends.
        boundary=defaultdict(set)
        for p in F:
            for q in near(p)&C:
                u,v=set(walk(p))&set(walk(q))
                boundary[u].add(v);boundary[v].add(u)
        assert len(components(boundary,lambda a:boundary[a]))==1
        assert Counter(map(len,boundary.values()))=={1:2,2:len(boundary)-2}
        hits=out&boundary.keys()
        assert len(hits)==len(F)+1 and hits.isdisjoint(seen)
        seen|=hits
    assert seen==out and len(out)==d+r
    tips={v for v in H if len(G[v])==2 and all(len(G[w])==2 for w in G[v])}
    assert len(tips)>=2-g and tips.isdisjoint(out)
    assert d+r<=b
    return dict(b=b,g=g,d=d,r=r,u=b-d-r,missing=n2-d-r,tips=len(tips),
                long=max(map(lambda i:len(contacts[i][t]),parts)))

def region(P,C,F,owner):
    assert valid(C)
    x,y,z=[sum(len(P.faces[p])==i for p in C) for i in (1,2,0)]
    assert len(C)==x+y+z
    q=len(F); D=4*x+6*y+2*z-7*q+10
    assert D>=0
    out=dict(q=q,x=x,y=y,z=z,D=D)
    if y:
        assert x==z==0 and q==2
        out.update(case='double')
    else:
        A={next(iter(f)) for f in F.values() if len(f)==1}
        for a in A:
            N=near(a)&C
            assert len(N)<=1 or len(N)==2 and all(N-{v}<=near(v) for v in N)
        B=C-A
        if B:
            assert all(near(p)&B for p in A)
            lines={t:(len(f),sum(len(near(p)&P.inter[t]) for p in f))
                   for t,f in F.items() if len(f)>=2}
            out.update(case='expanded',offset=shell(B,lines,owner,set(F)))
            assert D>=sum(s-3 for l,s in lines.values())>=len(lines)
        else:
            assert q==x<=3 and D>0
            out.update(case='clique')
    if D==0:
        assert not y and x==q and 2*z+10==3*q and edges(B)==len(B)-1
    if q==4 and D==0:
        assert z==1
    else:assert q+4*D>=6
    return out

def analyse(S):
    P=Poset(S)
    if P.n==1:
        assert P.dist()=={1:2}
        return dict(h=len(S),one=True)
    owner={p:t for t,A in P.inter.items() for p in A}
    assert len(owner)==sum(map(len,P.inter.values()))
    assert all(owner.get(q,t)==t for p,t in owner.items() for q in near(p))
    C=P.other;c=len(C)
    m=len(P.terminals);I=m+c-1
    assert C
    contacts=[{t:f for t in P.terminals if (f:=C[i]&P.touch[t])} for i in range(c)]
    nbr={t:{i for i,G in enumerate(contacts) if t in G} for t in P.terminals}
    assert sum(map(len,contacts))==I and all(nbr.values())
    reach={0};q=[0]
    for i in q:
        w=set().union(*(nbr[t] for t in contacts[i]))-reach
        reach|=w;q.extend(sorted(w))
    assert len(reach)==c
    T={t:terminal(P,t,nbr[t],owner,contacts) for t in sorted(nbr)}
    R=[region(P,s,f,owner) for s,f in zip(C,contacts)]
    u=sum(x['u'] for x in T.values());D=sum(x['D'] for x in R)
    assert 2*len(S)==9*m-9-c+D+2*u
    F={i for i,z in enumerate(R) if z['D']==0 and z['q']==4}
    mid=[{P.block[v] for p in s for v in walk(p)}-P.terminals for s in C]
    assert sum(map(len,mid))==P.n-m==len(set().union(*mid))
    assert all(any({x,y}<=mid[i]|contacts[i].keys() for i in range(c)) for x,y in P.arc)
    for i,M in enumerate(mid):
        source=P.sources&contacts[i].keys()
        sink=P.sinks&contacts[i].keys()
        assert source and sink
        assert all(source&P.down[x] for x in M|sink)
        assert all(sink&P.up[x] for x in M|source)
        assert all(P.down[x]|P.up[x]<=M|source|sink for x in M)
        if i in F:
            assert len(source)==len(sink)==2 and len(M)==4
            assert all(P.down[x]&P.sources==source and P.up[x]&P.sinks==sink for x in M)
            assert all(P.up[x]>=sink|M for x in source)
            assert len([x for x in M if P.down[x]&M==M-{x}])==1
            assert len([x for x in M if P.up[x]&M==M-{x}])==1
            assert sum(len(P.up[x]&M) for x in M)==5
    marks={i:set() for i in range(c)}
    for t,H in nbr.items():
        left=min(H-F or H)
        for i in H-{left}:marks[i].add(t)
    assert sum(map(len,marks.values()))==c-1
    switches=[]
    if c>=2 or not F:
        for base,top,up,down in [(P.sources,P.sinks,P.up,P.down),(P.sinks,P.sources,P.down,P.up)]:
            src=[base&f.keys() for f in contacts]
            snk=[top&f.keys() for f in contacts]
            trials={i for i in F if not marks[i]&base and any(len(nbr[t])>1 for t in snk[i])}
            assert all(all(nbr[s]<=F and nbr[s]&trials=={i} for s in src[i]) for i in trials)
            alt=set()
            for i in F-trials:alt.add((i,min(src[i])))
            for t in top:
                if len(nbr[t])>1:alt.add((min(nbr[t]),t))
            sign={0:0};labels={};q=[0]
            for i in q:
                for t in sorted(contacts[i]):
                    v=sign[i]^int((i,t) in alt)
                    if t in labels:assert v==labels[t];continue
                    labels[t]=v
                    for j in sorted(nbr[t]-{i}):
                        assert j not in sign
                        sign[j]=v^int((j,t) in alt);q.append(j)
            first={i for i in trials if not sign[i]}
            selected=first if len(first)*2>=len(trials) else trials-first
            on=base-set().union(*(src[i] for i in selected))
            off=set()
            for i in selected:
                loose={t for t in snk[i] if len(nbr[t])==1}
                off.add(next(iter(loose)) if loose else next(v for v in mid[i] if down[v]&mid[i]==mid[i]-{v}))
            forced_on=on|set().union(*(up[t] for t in on))
            forced_off=off|set().union(*(down[t] for t in off))
            assert forced_on.isdisjoint(forced_off) and forced_on|forced_off==set(range(P.n))
            assert len(on)+len(off)==len(base)-len(selected)
            switches.append(dict(side='sources' if base==P.sources else 'sinks',candidates=sorted(trials),
                used=sorted(selected),ones=sorted(on),zeros=sorted(off),cost=len(on)+len(off)))
        K=min(a['cost'] for a in switches)
        assert 2*len(F)+1-c<=4*(m-2*K)
        assert 2*(4*len(S)-35*K+17)>=31*(m-2*K)+8*u
    return dict(h=len(S),one=False,regions=R,terminals=list(T.values()),F=len(F),
                u=u,D=D,m=m,c=c,switches=switches)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('coords',help='a single quoted string of space-separated q:r cells')
    opts=a.parse_args()
    print(json.dumps(analyse(dec(opts.coords)),indent=2))
