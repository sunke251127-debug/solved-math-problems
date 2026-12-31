"""Independent, elementary lane construction for strict rankings at T>=5."""
from ports import DAG,reconstruct,check_witnesses
from ports_check import hitting
from itertools import product

def lanes(l,T=5):
    assert l>=1 and T>=5
    G=DAG(T)
    I=range(l);K=list(product(I,I));E=list(product(K,I))
    A=[('a',i) for i in range(2*l*l)]
    D={k:('d',k) for k in K};Z={i:('z',i) for i in I}
    U={(j,i):('u',j,i) for j,i in K};V={(j,i):('v',j,i) for j,i in K}
    P={e:('p',e) for e in E}
    for v in A+list(D.values())+list(Z.values())+list(U.values()):G.vertex(v,1)
    for v in V.values():G.vertex(v,2)
    G.clique(A);G.clique(list(D.values()));G.clique(list(Z.values()))
    for j in I:
        G.clique([U[j,i] for i in I])
        G.clique([V[j,i] for i in I])
        for i in I:G.forbid(Z[j],U[j,i])
    G.blocks={}
    for k,j in E:
        a,b=k;e=k,j
        G.vertex(P[e],pool=('out',j,b))
        G.arc(U[j,a],P[e],T-2)
        G.arc(P[e],D[k],T-3+j)
        for i,x in enumerate(A):
            v=('mark',i,e)
            G.blocks[i,e]=v
            G.vertex(v,pool=('entry',e))
            G.arc(x,v,1)
        G.group(('entry',e),P[e],1)
    for j,b in K:G.group(('out',j,b),V[j,b],1)
    G.cost=5*l*l-3
    assert len(G.blocks)==2*l**5
    def isolate(i,e):
        k,j=e
        a,b=k
        F=set(A)-{A[i]}
        F.update(set(D.values())-{D[k]})
        F.update(set(Z.values())-{Z[j]})
        F.update(u for (h,t),u in U.items() if h==j or t!=a)
        F.update(v for (h,t),v in V.items() if t!=b)
        F.update(P[k,h] for h in I if h!=j)
        return F
    G.isolate=isolate
    G.finish()
    assert reconstruct(G.ranked())==G.g
    return G

def main():
    if not __debug__:raise ValueError('Do not use -O')
    for l,T in [(1,5),(2,5),(2,8),(3,5),(4,5)]:
        G=lanes(l,T)
        seen=check_witnesses(G)
        assert seen==2*l**5
        if l<=2:
            dp,states=hitting(G.certificates())
            assert dp==5*l*l-2
        else:dp=states='-'
        print('lane, l, T, order, marks, blocker, dp, states:',l,T,len(G.g)-1,seen,G.cost+1,dp,states,flush=True)

if __name__=='__main__':main()
