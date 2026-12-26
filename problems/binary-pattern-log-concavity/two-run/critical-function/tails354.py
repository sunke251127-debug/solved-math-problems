"""High-column remainders, endpoint roots and branch tests for P=4,...,13."""
from range354 import CUTOFF,CENTERS,CAP,E4,E5,SHORT5,start,base,Q,root
from tails import E
from regular import C
from math import comb

def isolate(f,digits):
    assert max(f[:-1])<0 and f[-1]>0
    l=Q(int(digits),10**50)
    assert base.horner(f,l)<0<base.horner(f,l+Q(1,10**50))
    print("isolated",len(f)-1,"lower numerator",digits,"step 1e-50")

def odd(p,k,z):
    return Q(k+1,k+2)*(1-Q((k+1)*z**k,base.horner(base.mass(k,p,0),z)**2))

def check():
    assert CAP==354 and C==1000 and CUTOFF==180
    isolate(E4,"35334374614705499598349342142107926208054459568583177")
    isolate(E5,"28042755659122572564730393785646206906332565238606738")
    isolate(SHORT5[7][1],"33746774699940693113554830473379534419673287183088525")
    isolate(SHORT5[8][1],"31510697589236763974560620061557871276402190704224722")
    from switch2 import shift
    G={}
    for k in (6,7,8):
        N=2*k+2
        a,b,c=[base.row(k+i,k+i,N,5,0) for i in (-1,0,1)]
        assert a[:2]==[comb(N,4),(k-2)*(2*k-3)] and not any(a[2:])
        assert b[0]==comb(N,2) and c[0]==1 and not any(b[1:]+c[1:])
        G[k]=[Q((k+1)*(b[0]**2-a[0]),b[0]**2),-Q((k+1)*a[1],b[0]**2)]
    for z in [280,354]:
        assert base.horner(G[6],z)<base.horner(G[7],z)<base.horner(G[8],z)<0
    # Strict comparison to g5 for 280 <= z <= 354.
    C5=base.mass(5,5,0)
    C52=base.poly(C5,C5)
    a=base.poly([7*G[6][0]-6,7*G[6][1]],C52)
    a[-1]+=36
    v=shift(a,280)
    assert min(sum(c*comb(5-i,j-i)*74**i for i,c in enumerate(v[:j+1])) for j in range(6))>0
    assert odd(5,9,315)<0 and odd(5,7,280)<0
    print("p=5 three isolated transitions and active branches verified")
    assert odd(4,9,353)<Q(9,10)
    assert odd(5,5,280)<odd(5,7,281)<odd(5,7,280)<Q(7,8)
    assert [base.row(6+i,6+i,14,5,0) for i in (-1,0,1)]==[[1001,36,0],[91,0,0,0],[1,0,0,0]]
    previous=Q(131)
    for p in range(7,14):
        r,s,e,N,z=CENTERS[p]
        a=base.residual(r,s,N,p,e)
        root(a,z)
        assert previous+1<Q(z)<353
        previous=Q(z)
        print("P",p,"r,s,e,N",r,s,e,N,"z lower",z,"step 1e-20")
    for p in range(4,181):
        r0=185 if p==4 else start(p)
        v=Q(CAP,p*p)
        w=Q(2*CAP,p*(p-1))
        assert r0%2 and 2*w<r0 and 2*v<r0
        for r in [r0,r0+1]:
            B=(p+355)*(E(r,v) if p<180 else v**r)
            assert (12*p*r*(r+1)+2)*B<Q(1,C),('long',p,r)
        H=(Q(p,2*(p-1))+1/(4*w))*(E(r0,w) if p<180 else w**r0)
        assert 2*p*(r0+1)*(r0+2)*H<Q(4,5*C),('short',p)
    assert start(180)==9 and 11*Q(708,180*179)<9
    assert 4*(180-2)*comb(180,3)>=4*CAP*180**2
    print("PASS thresholds and high-column tails")
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    check()
