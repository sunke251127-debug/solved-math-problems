"""Local proof tests for the linear threshold in layers.tex.

Only the rational comparisons are meant for the whole numerical range.
The small digraphs test the local charging rules, not the asymptotic theorem.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from functools import lru_cache


def constants():
    # x and z bound s/n and 1/n. All adverse substitutions are monotone.
    x,z=Q(1,500),Q(1,1000)
    a,b,c=Q('0.435'),Q('0.2175'),Q('0.065')
    h=Q('0.12')
    assert a/2==b and Q(1,2)-a==c
    assert 230*x<=Q(1,2)
    assert h+z<2*c and h*(c-h/4)==Q('0.0042')
    assert 2*x+8*x*x+Q('0.0001')+z*z/4 < h*(c-h/4)
    assert 22*(b-z-Q(2,16))>=2
    assert 15*(b-2*z-Q('0.01'))>3
    assert 2*z/Q('0.01')<=Q('0.2')
    assert 206*(c-15*x)>=Q('7.2') and 206+22<=230
    assert a-16*x>Q('0.4') and 1+3*c<3*Q('0.4')
    assert (Q('0.4')-z)*(Q('0.2')-z)>Q('0.078')
    assert 4*Q('0.6')/Q('0.078')<32 and 230+32==262
    assert c-h/4-z/4>=Q('0.033')
    assert Q('0.2')*(Q('0.4')-z)-x-z>Q('0.07')
    assert 2/Q('0.2')+4/Q('0.07')<68
    assert 262+Q('2.5')*68==432
    assert 1-432*x>=Q('0.13') and Q('0.033')-Q('1.5')*x>=Q('0.03')
    # Local maxima have degree at most two as polynomials in s-2.
    # 1.5s^2 - ((s+2)^2/4+s) = (s-2)(5s+2)/4.
    for s in (2,3,4):
        assert Q(3,2)*s*s-Q((s+2)**2,4)-s==Q((s-2)*(5*s+2),4)
    for n in range(1,100):
        assert 2*(n-1)<=Q(n*n,4)+2
        for j in range(n+1):
            assert n*n//4-j*(n-j)==(n-2*j)**2//4
    print("Rational boundary checks passed")


@lru_cache(maxsize=6000)
def blockers(n,edges):
    E=set(edges)
    out={v:{w for u,w in E if v==u} for v in range(n)}
    def cuts(a,b,S):
        seen={a}
        todo=[a]
        while todo:
            i=todo.pop()
            for j in out[i]-seen-S:
                if j==b:
                    if i!=a:return False
                    continue
                todo.append(j)
                seen.add(j)
        return True
    R={}
    for a,b in E:
        L=set(range(n))-{a,b}
        R[a,b]=next(set(S) for r in range(n) for S in combinations(sorted(L),r)
                    if cuts(a,b,set(S)))
    return R


def orientation(n,E,O,stat):
    """O chooses just one direction of every present contact."""
    U=set(range(n))
    F=blockers(n,tuple(sorted(E)))
    s=max(2,1+max(map(len,F.values()),default=0))
    budget=sum(map(len,F.values()))
    N={v:{b for a,b in E if a==v}|{a for a,b in E if b==v} for v in U}
    assert all(((v,u) in O)^((u,v) in O) for v in U for u in N[v])
    double=Counter()
    # Large groups at a double star. Do not assume either degree cutoff.
    for u in U:
        J={v for v in N[u] if (v,u) in E and (u,v) in E}
        for z in U-{u}:
            for side in (0,1):
                M={v for v in J if ((v,z) if side else (z,v)) in O}
                if len(M)<=s:continue
                for v in M:
                    arc=(v,z) if side else (z,v)
                    assert u in F[arc]
                    double[arc,u]+=1
    assert max(double.values(),default=0)<=2 and double.total()<=2*budget
    stat["star charges"]+=double.total()
    T=Counter()
    H={v:{} for v in U}
    for u,v in E:
        Z=set()
        for w in N[u]&N[v]:
            if (w,u) in O and (v,w) in O:
                Z.add(w)
                continue
            arcs={(u,v)}|({(w,u),(w,v),(u,w),(v,w)}&O)
            [(a,b,c)]=[(a,b,c) for a,b,c in permutations((u,v,w))
                       if {(a,b),(b,c),(a,c)}<=arcs]
            assert b in F[a,c]
            T[(a,c),b]+=1
        for w in Z:
            good=[]
            for y in N[w]-{u,v}:
                forward=(w,y) in O
                arc=(w,y) if forward else (y,w)
                others={r for r in Z if ((r,y) if forward else (y,r)) in O}
                if len(others)>=s+2:
                    assert {u,v}&F[arc]
                    good.append(arc)
            if good:H[w][u,v]=good
    assert max(T.values(),default=0)<=3 and T.total()<=3*budget
    stat["transitive incidences"]+=T.total()
    whole=Counter()
    isolated=Counter()
    for w,links in H.items():
        deg=Counter(v for uv in links for v in uv)
        local=Counter()
        for (u,v),good in links.items():
            assert (w,u) in O and (v,w) in O
            if deg[u]==deg[v]==1:
                for arc in good:
                    isolated[arc]+=1
                continue
            if deg[u]>=deg[v]:
                assert u in F[v,w] or all(t in F[v,w] for a,t in links if a==u and t!=v)
                local[v,w]+=1
            else:
                assert v in F[w,u] or all(t in F[w,u] for t,b in links if b==v and t!=u)
                local[w,u]+=1
        assert all(k<=2*len(F[arc]) for arc,k in local.items())
        whole.update(local)
    assert all(k<=2*len(F[arc]) for arc,k in isolated.items())
    assert whole.total()<=4*budget
    stat["nonisolated incidences"]+=whole.total()
    stat["isolated charges"]+=isolated.total()
    stat["orientations"]+=1


def small_graphs():
    stat=Counter()
    pairs=list(combinations(range(4),2))
    for digits in product(range(5),repeat=len(pairs)):
        E=set()
        O=set()
        for (a,b),x in zip(pairs,digits):
            if x==0:continue
            e=(a,b) if x%2 else (b,a)
            E.add(e)
            O.add(e)
            if x>2:E.add(e[::-1])
        orientation(4,E,O,stat)
    assert stat['orientations']==5**6
    # Nonvacuous stars, isolated and nonisolated cyclic incidences.
    for size in range(1,5):
        I=range(1,1+size)
        B=range(1+size,8+size)
        y=8+size
        E={(0,i) for i in I}|{(i,w) for i in I for w in B}
        E|={(w,0) for w in B}|{(w,y) for w in B}
        for G in (E,{(b,a) for a,b in E}):orientation(y+1,G,G,stat)
        E={(0,i) for i in B}|{(i,0) for i in B}|{(i,y) for i in B}
        H={(a,b) for a,b in E if a<b}
        orientation(y+1,E,H,stat)
    assert all(stat[key]>0 for key in
        ('star charges','transitive incidences','isolated charges','nonisolated incidences'))
    print("Local charging checks",dict(stat))

def squares():
    # All orientations of K_3,3, also allowing both arcs on every edge.
    L,R=range(3),range(3,6)
    pairs=list(product(L,R))
    tested=0
    for word in product((1,2,3),repeat=9):
        E=set()
        for (a,b),m in zip(pairs,word):
            if m&1:E.add((a,b))
            if m&2:E.add((b,a))
        if 3 not in word:continue
        F=blockers(6,tuple(sorted(E)))
        pay=Counter()
        for (a,b),m in zip(pairs,word):
            if m!=3:continue
            for i,j in product(L,R):
                if i==a or j==b:continue
                P=[a,b,i,j]
                for u in (P,P[::-1]):
                    for d in range(4):
                        x,y,z,w=u[d:]+u[:d]
                        if {(x,y),(y,z),(z,w),(x,w)}<=E:
                            assert {y,z}&F[x,w]
                            pay[(x,w),min({y,z}&F[x,w])]+=1
                            break
                    else:continue
                    break
                else:raise AssertionError((a,b,i,j,E))
        assert pay.total()==word.count(3)*4
        assert max(pay.values(),default=0)<=4*3
        tested+=1
    assert tested==3**9-2**9
    print("Bipartite supports with a double pair",tested)


def forced():
    # bit one selects a left endpoint and bit two a right endpoint.
    # state 0 selects the middle, and 3 uses one extra entry on this route.
    # Vertices 0,1 on one side and 2,3,4,5 on the other.
    U=range(6)
    pairs=list(product(range(2),range(2,6)))
    checks=0
    used=0
    for word in product((0,1),repeat=len(pairs)):
        E={p if m else p[::-1] for p,m in zip(pairs,word)}
        for reverse in (False,True):
            D={(v,u) for u,v in E} if reverse else E
            out={u:{b for a,b in D if a==u} for u in U}
            for u,J in out.items():
                if not J:continue
                direct={(a,b) for a,b in D if b in J and a!=u}
                paths={(a,b) for a,b in D if a in J and b!=u
                       and sum((v,b) in D for v in J)>=4}
                assert not direct&paths
                assert len(direct)+len(paths)>=sum(sum(v in e for e in D)-1 for v in J)-3*6
                if not paths:continue
                used+=1
                for a,b in paths:
                    for row in product(range(4),repeat=6):
                        if row[a]&1 or row[b]&2:continue
                        lost=sum(not(row[v]&1 or row[w]&2) for v,w in D)-1
                        if lost+row.count(3)<=1:
                            assert row[u]&1
                        checks+=1
    assert used and checks
    print("Forced-endpoint rows at excess two",checks,"active cases",used)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    constants()
    small_graphs()
    squares()
    forced()
    print("Linear-scale proof checks passed")
