"""Remaining rational constants and transfer between the two saddle coordinates."""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
def series(t):
    x=sum(t**i/factorial(i) for i in range(100))
    return x,x+2*t**100/factorial(100)
@lru_cache(None)
def root(t):
    from math import isqrt
    u=isqrt(t.numerator*10**24//t.denominator)
    return Q(u,10**12),Q(u+1,10**12)
def y(t,z):
    l,h=series(t)
    # bound using independent endpoints
    out=[]
    for v in [l,h]:
        for r in [l,h]:
            a=t/(r-1)
            out.extend(1+t/2+(1-a-t/2)/q for q in root(1+4*z*t*t*v/(v-1)**2))
    return min(out)/t,max(out)/t
def verify():
    lo,hi=Q(561,8),Q(583,8)
    # theta=(sqrt(1+4z)-1)/(sqrt(1+4z)+1)
    assert (1+4*hi)*11**2<189**2 and 1+4*lo>16**2
    th=Q(89,100);j=115
    assert 0 < th < 1 and 4+1/lo < Q(41,10)*(1-th**(j+1))**2
    assert (1+th**(j+1))/(1-th**(j+1))<Q(1001,1000)
    assert Q(41,10)*(j+1)**2*th**(j+1)*Q(1001,1000)/(lo*16)<Q(1,10000)
    assert th*Q(j+2,j+1)**2<1
    assert Q(41,10)*385*th**385*384**2<Q(1,10000)
    assert th*Q(385,384)**3<1
    # y=M/t decreases with t, and increases with z here.
    t=Q(23,2);b=Q(25,2)
    l=y(b,lo)[0];h=y(t,hi)[1]
    assert t*l>2 and b*h<3
    d=Q(5,4)
    assert Q(3,16)<l-d/(240*t) and h+d/(240*t)<Q(31,128)
    assert t > 0 and 20*d*Q(1255,100)**2 < 384*t
    print("PASS reference derivative, parity cutoff, saddle coordinate overlap")
    # Convexity and local integer probes in columns 114..383.
    assert Q(5,10**12)+383**2*Q(5,10**10)**2/100<Q(9,10000)*Q(1,10**8)
    assert 383**2*(Q(5,10**12)+Q(1,400)*Q(1,10**8))/25<Q(1,1000)**2
    assert 383**2*Q(1,10**6)**2/100<Q(1,10000)
    # T - T(model) bound for the slope bracket in q=1/k
    e=Q(3,10**14); m=384
    DD=Q(35,100)
    J=8;H=Q(13,10)
    assert DD > 0
    inverse = Q(1, DD)
    dD = J*inverse**2 + 2*J*J*Q(5,4)*inverse**3
    dL = Q(J,2)*inverse**2
    dS = 2*J*inverse**2
    err=(1+Q(1,384))*e*(dD+4*m*dL+m*dS+(4*m*m+H*m)/DD)
    assert err<Q(1,10**6)
    assert 2*Q(385,10**6)+Q(2,10000)*Q(385,384)<Q(1,100)
    assert Q(27,10**7)-Q(8,10**6)**2/(2*Q(5,100))>0
    print("PASS central probes and strict adjacent-k loss <0.01/(k(k+1))")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify()
