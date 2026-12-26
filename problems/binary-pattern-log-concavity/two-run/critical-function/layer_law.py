"""Two-parameter Taylor coefficients for the offset between reference and actual patterns."""
from motion_constants import constants
from edge_contacts import CENTERS,W
from tie_jets import D as SCALE
from second import D,Box
from onset_local import digits
from fractions import Fraction as Q

def value(q):
    assert D%SCALE==0
    return Box(q[0]*(D//SCALE),q[1]*(D//SCALE))
def tiny(s):
    l=int(Q(s)*D)
    return Box(l,l+D//(10**18))
def offsets(k):
    f,r=constants(k)
    G={x:value(y) for x,y in f.items()}
    R={x:value(y) for x,y in r.items()}
    x,l=[int(Q(s)*W) for s in CENTERS[k]]
    x=Box((x-10**14)*(D//W),(x+10**14)*(D//W))
    a=Box((l-1000)*(D//W),(l+1000)*(D//W))
    C=G[2,0,0]
    B=-G[0,1,0]
    A=B+R[0,1,0]
    h,m=G[1,1,0],G[1,0,1]
    D2=R[0,2,0]
    Vv=G[0,0,1]
    V02=G[0,0,2]-m*m/(4*C)
    V11=G[0,1,1]-m*h/(2*C)
    V20=G[0,2,0]-h*h/(4*C)
    b=Vv/A
    E=C/A
    c=(V02+V11*b+(V20-D2)*b*b)/A
    y=-(m+h*b)/(2*C)
    sig=2*a*B/A
    d=sig-2*a
    tau=(2*B*b-Vv+V11*d+2*V20*b*d-2*D2*b*sig)/A
    chi=(B*(2*sig-3*a)+V20*d*d-D2*sig*sig)/A
    gamma=x-h*d/(2*C)
    bounds={114:["5502.595167109608685393","299646.238985326534947726","16.290775780568982997","2.119799182250870586"],
            116:["5476.729467034270901627","290353.796914249933369520","17.277716089976844950","2.038038275103105114"]}
    for z,t in zip([b,c,y,E],bounds[k]):
        u=tiny(t)
        assert u.lo<=z.lo<=z.hi<=u.hi,(k,t,z)
    print("Powers: z first; all decimal data are lower endpoints of width 1e-14")
    for s,z in zip(("b","c","y","E","sigma","tau","chi","gamma","1/E","1/A"),(b,c,y,E,sig,tau,chi,gamma,1/E,1/A)):
        print(k,s,digits(z,14))
    assert sig.lo>2*a.hi and x.lo>gamma.hi
    return sig,tau,chi,gamma
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    for k in (114,116):offsets(k)
    print("PASS second order layer data and independent base-curve comparisons")
