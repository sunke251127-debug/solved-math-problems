"""Arithmetic separation from the common cap H(p)=70.136221p^2+5477p+301000."""
from medium_order import U,O,P,lin,positive,endpoints,W0,Q
from medium_curves import LOW,HIGH

def check():
    assert P==2623 and W0==Q(P,381289)
    cap=[Q("70.136221"),Q(5477,P),Q(301000,P*P)]
    for k in [114,116,118]:
        u,z=endpoints(k)
        assert abs(u[0]-U[k])+Q(1,P)<Q("0.001")
        positive(lin((1,[Q("0.009")]),(1,u),(-1,[u[0]])),0,1)
        positive(lin((1,[Q("0.009")]),(-1,u),(1,[u[0]])),0,1)
        # Raw margin H(p)-W_k(p) is squeezed between p^2 times these polynomials.
        lo=lin((1,cap),(-1,z),(-HIGH,[0,0,Q(1,P*P)]))
        up=lin((1,cap),(-1,z),(-LOW,[0,0,Q(1,P*P)]))
        for i in range(4):
            positive(lin((1,[Q("0.0007")]),(-1,up)),Q(i,4),Q(i+1,4))
        if k==114:
            positive(lo,W0,Q(P,372913))
            positive([-a for a in up],Q(P,372912),1)
            samples=[372912,372913]
        elif k==116:
            positive(lo,W0,1)
            samples=[2623,381289]
        else:
            positive(lo,Q(P,2792),1)
            positive([-a for a in up],W0,Q(P,2793))
            samples=[2792,2793]
        for p in samples:
            def value(s):return p*p*sum(c*Q(P,p)**i for i,c in enumerate(s))
            print("H-W",k,p,"interval units 1e-3",value(lo)*1000//1,-(-value(up)*1000//1))
        print("PASS",k,"offset and weight widths")
        assert O(k-1,Q("70.125"))+Q(1,20000)<O(k+1,73)<Q(k+1,k+2)
        # log-derivative of lambda^j/A^2 bounded by j/lambda.
        j=k+1
        assert (Q(j+1,j+2)-O(j,73))*j/70<Q("0.001")
    t=Q(1,381289)
    for k,a,b,c,e in [(114,"70.136152373570","5502.595167","299646.238985",20068000),
                       (116,"70.136220275115","5476.729467","290353.796914",18054054)]:
        a,b,c=map(Q,(a,b,c))
        # v between 0 and 1/381289
        d=[cap[0]-a-Q(1,10**12),(5477-b-Q(1,10**6))*t,
           (301000-c-Q(1,10**6)-HIGH)*t**2,-e*t**3]
        positive(d,0,1)
        assert cap[0]-a+max(5477-b,0)*t+(301000-c-LOW)*t*t<Q("0.00007")
        assert abs(U[k]-Q("24.291973" if k==114 else "24.715797"))+Q(20,381289)<Q("0.01")
        print("PASS",k,"unbounded part")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    check()
