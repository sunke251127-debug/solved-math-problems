"""Checks for the ordered-component bound and classification in layers.pdf.

Standard Python 3.10+. A generated graph is synthetic. To save a shared-middle
example use python forest.py --network new_file.json. The accuracy tests use
route witnesses and integer arithmetic independently of the recognizer.
"""
from collections import Counter
from itertools import combinations,product
import argparse,json,sys
from pathlib import Path
from large_excess import split, best
from layers import Layers
from recognize import recognize


def arcs(routes):
    return dict(left_middle=sorted({(x,y) for x,y,_ in routes}),
                middle_right=sorted({(y,z) for _,y,z in routes}))


def family(t,C,p=None,h=10,rounding=0):
    """Return compulsory and optional routes, labelled centers and groups."""
    s=C-3
    if p is None:p=best(t,s)
    q=t-p
    T=[f'D{i:03}' for i in range(t)]
    side={u:(0 if i<p else 2) for i,u in enumerate(T)}
    rows={}
    groups={}
    must=set()
    choices=set()
    def triple(*X):
        assert {side[x] for x in X}=={0,1,2}
        return tuple(sorted(X,key=side.get))
    def group(i,j,m):
        assert m>=1
        key=(i,j)
        Z=set()
        for k in range(m):
            z=f'Z{len(groups)}_{k}'
            side[z]=3-side[i]-side[j]
            Z.add(z)
            must.add(triple(i,j,z))
        groups[key]=Z
    for k,i in enumerate(T):
        d=q if k<p else p
        b=(C-d+((rounding>>k)&1))//2
        rows[i]=[f'X{k}_{l}' for l in range(b)]
        for a,x in enumerate(rows[i]):
            side[x]=1 if a<h else 2-side[i]
            group(i,x,C-1-b)
        for x in rows[i]:
            if side[x]!=1:continue
            for y in rows[i]:
                if side[y]!=1:choices.add(triple(i,x,y))
            for j in T:
                if side[i]!=side[j]:choices.add(triple(i,x,j))
    for i,j in product(T[:p],T[p:]):
        group(i,j,C-1-len(rows[i])-len(rows[j]))
    assert not (choices & must)
    return must,choices,set(T),{i:set(y) for i,y in rows.items()},groups,side


def witnesses(t,C,h=10,rounding=0,all_triples=False):
    K=t+C-3
    must,choices,T,S,Z,side=family(t,C,h=h,rounding=rounding)
    routes=must|choices
    F=max(split(t,C-3,p) for p in range(t+1))
    assert len(side)==F
    graph=Layers(arcs(routes))
    assert graph.n==F and len(graph.routes)==len(routes)
    assert {tuple(graph.names[x] for x in e) for e in graph.routes}==routes
    flow,cut=graph.cut()
    assert flow==t and {graph.names[i] for i in cut}==T
    # Bit sets test coverage of every route by each proposed cut.
    through={x:0 for x in side}
    for k,e in enumerate(sorted(routes)):
        for x in e:through[x]|=1<<k
    full=(1<<len(routes))-1
    certified=set()
    def confirm(N,people):
        assert len(N)<=K and people<=N
        once=seen=0
        for x in N:
            r=through[x]
            once=(once & ~r) | (r & ~seen)
            seen|=r
        assert seen==full
        for x in people:
            assert once & through[x]
        certified.update(people)
    confirm(T,T)
    for i in T:confirm((T-{i})|S[i],S[i])
    seen_by={x:0 for x in side}
    for k,((i,j),group) in enumerate(Z.items()):
        W=(T-{i,j})|((S[i]|S.get(j,set()))-{i,j})|group
        assert len(W)==K
        confirm(W,group)
        for x in W:seen_by[x]|=1<<k
    assert certified==side.keys()
    if all_triples:
        # Every triple meeting T and all W_e must be compulsory or optional.
        # One extra, previously unused label in each layer tests new points.
        mask=(1<<len(Z))-1
        part=[[x for x in side if side[x]==j]+['new'+str(j)] for j in range(3)]
        for L in part:seen_by[L[-1]]=0
        ways=trials=0
        for i in T:
            right=side[i]==2
            for y in part[1]:
                need=mask&~(seen_by[i]|seen_by[y])
                for x in part[0 if right else 2]:
                    if right and x in T:continue
                    trials+=1
                    if not (need&~seen_by[x]):
                        triple=(x,y,i) if right else (i,y,x)
                        assert triple in routes
                        ways+=1
        assert ways==len(routes)
        print("triple tests meeting T",trials,"allowed",ways)
    for extra in (set(),set(sorted(choices)[::2]),choices):
        G=arcs(must|extra)
        same=recognize(G,t,K)
        assert same['accepted'] and same['pivotal']==F and set(same['minimum_cut'])==T
        assert same['optional']==len(extra)
        G['middle']=['unused']
        G['left_middle']+=[G['left_middle'][0],('isolated left','unused')]
        assert recognize(G,t,K)['accepted']
    if choices:
        e=min(choices)
        assert recognize(arcs(routes-{e}),t,K)['accepted']
    # Dropping a compulsory route or adding a wrong predecessor must fail.
    f=min(must)
    assert not recognize(arcs(routes-{f}),t,K)['accepted']
    if h:
        x=next(v for v in S[min(T)] if side[v]==1)
        j=next(i for i in T if i!=min(T) and side[i]==0)
        z=min(Z[min(T),x])
        bad=routes|{(j,x,z)}
        assert not recognize(arcs(bad),t,K)['accepted']
    print('extremal',t,K,'pivotal',F,'required',len(must),'optional',len(choices))
    return arcs(routes)


def scalars():
    total=0
    # Evaluate the unnormalized inequality, including v=0 and u>r.
    for r in range(2,14):
        for u in range(r+5):
            for v in range(u+1):
                for a,b in product(range(13),repeat=2):
                    Y=2*(u-v)+a-b
                    # r times the estimate before completing squares.
                    if v>=r:
                        z=0
                    else:
                        z=max(0,r*(u+v)-4*u*v,r*u-u*v)
                        z+=a*(r-v)+b*max(0,r-u)
                    assert 16*z<=4*r*r+4*r*abs(Y)+Y*Y+12*(a+b)*r+4*(a*a+b*b)
                    total+=1
    print("ordered local cases",total)
    count=0
    for t in range(6,241):
        C=(13*t*t+71)//72+5*t
        assert C>=6*t
        F=split(t,C-3,best(t,C-3))
        assert F==max(split(t,C-3,g) for g in range(t+1))
        assert F>split(t,C-3,0)
        for g in range(1,t+1):
            L=t-g
            assert 3*(C-t-3*g)**2-8*L*C-16*L*L-4*t*t>=0
            assert 9*(C-t-3*g)**2-24*L*C-48*L*L-16*L*g>=12*t*t
            for r in range(2,g+1):
                # 144t times the left side of the component estimate,
                # followed by 144t times its upper bound.
                actual=(18*t*r*r*(r-1)+9*t*L*r*r+4*t*r*(r*r-1)+96*t*(r-1)**2+
                        54*L*r*(2*r+L)+36*t*r-72*t*(r-1)*(C-L-2*g))
                upper=t*(r-1)*(22*r*r+9*(t-r)*r-72*C+306*t)
                assert actual<=upper
                if 2*r<=t:assert upper<0
                if upper>=0:
                    assert upper<144*t*(F-split(t,C-3,g))
                count+=1
    print("component comparisons",count)


def forest_orders():
    total=0
    # Bit set columns, vertices introduced in order with at most one parent.
    for n in range(1,6):
        for row in product(range(4),repeat=n):
            union=0
            for x in row:union|=x
            repeated=sum(x.bit_count() for x in row)-union.bit_count()
            y=sorted(2*x-3 for x in row)
            A=[2*i-n+1 for i in range(n)]
            assert 3*sum(a*a for a in A)==n*(n*n-1)
            assert sum(b-a for a,b in combinations(y,2))==sum(a*b for a,b in zip(A,y))
            for parent in product(*(range(i+1) for i in range(n))):
                cost=sum((row[i]&row[j]).bit_count() for i,j in enumerate(parent) if j<i)
                assert cost<=repeated
                total+=1
    print('rooted forest checks',total)


def main():
    if not __debug__ or sys.version_info<(3,10):
        raise RuntimeError("Use Python 3.10+ with assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--network',type=Path,help='Write the t=6,K=40 example to a new JSON file')
    args=p.parse_args()
    data=witnesses(6,37,all_triples=True)
    if args.network:
        with args.network.open('x',encoding='utf8') as fp:
            json.dump(data,fp,ensure_ascii=False,indent=1)
            fp.write('\n')
    for t,C,h,bits in [(6,37,0,0),(6,37,17,0),(6,38,8,0),(7,44,10,13),(8,52,15,135)]:
        witnesses(t,C,h,bits)
    try:
        recognize(data,6,39)
        raise AssertionError('Accepted an input outside the theorem')
    except ValueError:pass
    # Huge products must be rejected before route expansion.
    star={'left_middle':[(f'a{i}','x') for i in range(10000)],
          'middle_right':[('x',f'z{i}') for i in range(10000)]}
    q=recognize(star,6,40)
    assert not q['accepted'] and q['routes']==10**8
    forest_orders()
    scalars()
    print('Ordered components and equality structures passed.')


if __name__=='__main__':main()
