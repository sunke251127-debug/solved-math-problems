"""Reproducible finite checks for Section 7 of layers.pdf. Standard Python 3.10+."""
from itertools import combinations,product
from fractions import Fraction as Q


def phi(z):
    return z*z//4


def split(t,s,p):
    q,C=t-p,s+3
    v=t+(C-1)*p*q+p*phi(C-q)+q*phi(C-p)
    assert 4*(v-t)==t*C*C+(t-4)*p*q-p*((C-q)%2)-q*((C-p)%2)
    return v


def best(t,s):
    if t<4:return 0
    p=t//2
    return p-(t%2==0 and (p-s-3)%2)


def chains(t,s):
    B=(s+4-t)//2
    return t+B+t-1+sum((B+i)*(s+2-B-i)+i*(i+1)//2 for i in range(t))


def algebra():
    formulas=0
    for t in range(1,152):
        for s in (0,1,t,t+1,t*t//24,t*(t+1)-1,t*(t+1),t*(t+1)+1):
            f=split(t,s,best(t,s))
            assert f==max(split(t,s,p) for p in range(t+1))
            if s>=t:
                x=chains(t,s)
                c=s+3
                m=2*((s+4-t)//2)+t-1
                assert 12*x==12*t+3*t*c*c+t*(t*t-1)-3*t*(m-c)**2-6*(t-1)*(m-1)
                if 24<=t<=s<=t*t//24:
                    assert (x-f)*48>=t**3+12*t*t-16*t-24*(t-1)*(s+2)>0
            formulas+=1
        if t<3:continue
        C=t*(t+1)+3
        k=t-1
        assert C*C-(2*t+6)*C-10*t+25>=0
        assert (C-3*k+2)**2-2*k*C-5*k*k-2==k**4-2*k**3+3*k*k-10*k+47>0
        for g in range(2,t+1):
            r,l,z=g-1,t-g,1+Q(2,g)
            v=g*(l+Q(C,2)-z*Q(C-l,2)+Q(r,2)*(1+Q(1,g))**2
                 +Q(k,4)*(1+z*z)+Q(1,2*k))
            assert v==t*t+t-C-(l-1)*(l-Q(1,g)+Q(1,2*k))-Q(1,2*g)<0
        K=t+C-3
        for r in range(1,t+1):
            assert split(r,K-r,best(r,K-r))>=1+2*K+split(r-1,K+1-r,best(r-1,K+1-r))
            formulas+=1
    print('Parity, chain, transition and induction rows',formulas)


def check_family(t,s,p=None):
    # Endpoint labels are pairs. The label of each entire middle group is its contact.
    # Checking all routes against a set of entire groups checks every individual
    # member, since those vertices occur on separate routes with the same ends.
    K=t+s
    T={('a' if i<(p if p is not None else t) else 'c',i) for i in range(t)}
    S={}
    m={}
    if p is None:
        for i in range(t):
            a=('a',i)
            b=(s+4-t)//2+i
            S[a]={('c',x) for x in range(b)}
            for c in S[a]:
                j=max(0,c[1]-(s+4-t)//2+1)
                m[a,c]=s+2-b+j
        size=chains(t,s)
    else:
        for i in range(t):
            a=('a' if i<p else 'c',i)
            d=(t-p if i<p else p)
            b=(s+3-d)//2
            S[a]={('c' if i<p else 'a',t+i*(s+4)+x) for x in range(b)}
            for x in S[a]:
                m[(a,x) if i<p else (x,a)]=s+2-b
        for i,j in product(range(p),range(p,t)):
            a,c=('a',i),('c',j)
            m[a,c]=s+2-len(S[a])-len(S[c])
        size=split(t,s,p)
    V=set().union(*m)
    assert all(v>0 for v in m.values()) and len(V)+sum(m.values())==size
    # Matching of t contacts and cover T are certificates for the minimum.
    pick={max(S[a]) for a in T}
    assert len(pick)==t and not T&pick and all(T.intersection(e) for e in m)
    seen=set()
    def check(U,edge=None):
        assert U<=V and len(U)+m.get(edge,0)<=K
        for e in m:
            hit=U.intersection(e)
            if e==edge:assert not hit
            else:
                assert hit
                if len(hit)==1:seen.update(hit)
    check(T)
    if p is None:
        check(V-T)
        for a,c in m:
            j=min(u[1] for u in T if c in S[u])
            check((S[a]-{c})|{u for u in T if u[1]>=j and u!=a},(a,c))
    else:
        for u in T:check((T-{u})|S[u])
        for e in m:
            U=T.difference(e)
            for u in T.intersection(e):U|=S[u].difference(e)
            check(U,e)
    assert seen==V
    return size


def covers(t,p,h):
    # Generate every graph with this particular cover, bipartite core and disjoint
    # unions of exterior neighborhoods on the two sides. No layer assumptions on marks.
    opposite=lambda i,j:(i<p)!=(j<p)
    D=list(product(range(p),range(p,t)))
    E=D+[(i,t+h*(i>=p)+j) for i,j in product(range(t),range(h))]
    T=set(range(t))
    sub=[{j for j in T if w>>j&1} for w in range(1<<t)]
    tested=positive=0
    for word in range(1<<len(E)):
        edges=[e for j,e in enumerate(E) if word>>j&1]
        core=[e for e in edges if e[1] in T]
        S=[{b for a,b in edges if i==a and b not in T} for i in T]
        deg=[sum(i in e for e in core) for i in T]
        b=list(map(len,S))
        gamma=sum(b)-len(set().union(*S))
        # For each edge e compute the minimum cost of hitting exactly the others
        # while avoiding both endpoints. Enumerate the chosen cover subset. Outside
        # neighbors of all remaining vertices are then forced (bar e itself).
        savings=0
        for e in edges:
            i,x=e
            a=T.difference(e)
            def cost(U):
                out=set()
                for j in T-U:
                    if x in S[j] and j!=i:return 10**5
                    out.update(S[j])
                out.discard(x)
                return len(U)+len(out)
            exact=min(cost(U) for U in sub if U<=a and all(f==e or U.intersection(f) for f in core))
            ref=t-2+b[i]+(b[x] if x in T else 0)
            assert exact<=ref
            savings+=ref-exact
        positive+=savings>0
        lim=0
        for i,j in combinations(T,2):
            if opposite(i,j):
                assert not S[i]&S[j]
                lim+=b[i]*max(0,1-Q(b[j],p if j<p else t-p))
                lim+=b[j]*max(0,1-Q(b[i],p if i<p else t-p))
            else:
                r=(p if i<p else t-p)-1
                u,v=len(S[i]-S[j]),len(S[j]-S[i])
                lim+=u*max(0,1-Q(v,r))+v*max(0,1-Q(u,r))+(t-1-r)*(min(u,v)<r)
        assert savings<=lim
        C=t*(t+1)+3
        loss=sum(phi(C-deg[i])-b[i]*(C-deg[i]-b[i]) for i in T)
        score=t+(C-1)*len(core)+sum(phi(C-d) for d in deg)
        assert lim<=loss+gamma
        assert score<=split(t,C-3,best(t,C-3))
        tested+=1
    return tested,positive


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    algebra()
    assert check_family(4,20,1)==533>split(4,20,0)==532
    assert check_family(4,4,1)==53>split(4,4,0)==52
    assert check_family(24,24)==5249>split(24,24,11)==5113
    assert check_family(24,24,11)==5113
    n=4
    for t in range(3,12):
        for s in {t,t+1,2*t,t*t+t}:
            for p in range(t+1):
                if s<t*t+t or t<=5 or p==best(t,s):
                    check_family(t,s,p)
                    n+=1
            check_family(t,s)
            n+=1
    print('Verified constructions, all individual witnesses',n)
    stats=[covers(t,p,h) for t,h in ((3,3),(4,2),(5,1)) for p in range(t//2+1)]
    print('Cover graphs and graphs with positive savings',*map(sum,zip(*stats)))
    print('Large-excess checks passed')
