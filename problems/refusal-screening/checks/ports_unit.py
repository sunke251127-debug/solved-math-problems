"""All unit arcs. This is a rooted DAG statement, not a strict-list realization."""
from ports import component,DAG,modular,check_witnesses
from ports_check import hitting

def unweight(old,T):
    double=old.double
    assert T>=(7 if double else 5)
    G=DAG(T)
    G.double=double
    G.blocks=old.blocks
    G.isolate=old.isolate;G.cost=old.cost
    # Keep primary vertices, remove the extra right-side relays used for rank distinctness.
    for v in old.g:
        if v!='s' and v[0]!='relay':G.vertex(v)
    def chain(u,v,w):
        assert w>=1
        for j in range(1,w):
            z=('unit',u,v,j)
            G.vertex(z)
            G.arc(u,z,1)
            u=z
        G.arc(u,v,1)
    def tail(x,l):
        if l:
            v=('end',x)
            G.vertex(v)
            chain(x,v,l)
    R=old.rt
    # Only R.D can be entered downstream and also start a conflict.
    # Put the padding into the approach and exit, never into the conflict.
    for v in old.entry:chain('s',v,(5 if double else 3) if v in R.D else 1)
    for u,v in old.selections:chain(u,v,1 if u in R.D else T-1)
    for (a,f),b in G.blocks.items():
        chain(old.lt.port[a] if double else ('A',a),b,1)
        chain(b,R.port[f],1)
    if double:
        L=old.lt
        for (k,i),p in L.port.items():
            u,v=L.M[k][i]
            chain(L.U[u],p,1)
            chain(L.D[k],p,2)
            chain(p,L.V[v],1)
        for v in L.V:tail(v,T-3)
    for (k,i),p in R.port.items():
        u,v=R.M[k][i]
        chain(R.U[u],p,5 if double else T-2)
        chain(p,R.V[v],1)
        chain(p,R.D[k],1)
    if double:
        for v in R.V:tail(v,T-7)
    for x in R.D:tail(x,T-6 if double else T-4)
    G.finish()
    assert all(y==1 for r in G.g.values() for y in r.values())
    return G

def main():
    for two in [False,True]:
        for M,h,T,exact in [(modular(1,[0]),1,None,True),([[(0,0)],[(1,1)]],1,None,True),
                 (modular(3,[0,1]),1,None,True),(modular(3,[0,1]),1,10,True),
                 (modular(3,[0,1]),2,None,False)]:
            if T==None:T=7 if two else 5
            G=unweight(component(M,h,two),T)
            w=check_witnesses(G)
            P=G.certificates()
            assert all(len(s)==T for s in P)
            if exact:answer,states=hitting(P);assert answer==G.cost+1
            else:answer='-';states='-'
            print('unit, n, T, order, paths, witness checks, formula, dp, states:',len(M)**h,T,len(G.g)-1,len(P),w,G.cost+1,answer,states,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    main()
