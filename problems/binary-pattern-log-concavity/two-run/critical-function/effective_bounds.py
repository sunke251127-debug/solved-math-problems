"""Parameter overlap, integer-grid slack and adjacent-root comparisons at p>=381288."""
from fractions import Fraction as Q
from frontier_bounds import root,series,y
def verify():
    t=Q(23,2);T=Q(25,2)
    t0=Q(229,20);t1=Q(251,20)
    a=Q(561,8);b=73
    v=Q(1,381288)
    assert v<Q(45,2**24)
    assert (1+4*b)*11**2<189**2
    l=y(T,a)[0]
    A,B=series(t)
    eta=t*t*B/(A-1)**2
    g=1+t*v
    h=(g+t/2+(g-t/2)/root(1+4*b*eta/(1-t*v)**2)[1])/t
    assert t*l>2 and T*h<3
    d=Q(5,4)
    assert Q(3,16)<l-d/(240*t)-v/240 and h+d/(240*t)<Q(31,128)
    assert t > 0 and t1 > 0 and 20*d*t1**2 < 384*t
    A,B=series(t0)
    eta=t0*t0*B/(A-1)**2
    assert 4*b*eta/(1-t1*v)**2<Q(42,100)
    assert 1-(t1*v)**2+Q(8,10)*(1-(t1*v)**2-eta)>1
    assert t1*t1/(4*a)<1 and t1*t1<160
    # M/t > 1/10 and < 1/3 here
    assert Q(1,10)*t1<1+Q(8,10)*(1-t0/(A-1))
    assert 2*(1+t1*v)+Q(2,10)*t1/2<t0/3
    # Calculator search band y=n/(kp) in direction I.
    def upper(t):
        C,D=series(t)
        r=root(1+4*b*t*t*D/((C-1)**2*(1-t*v)**2))[1]
        return (1+t*v+t/2+(1+t*v-t/2)/r)/t
    assert y(t0,a)[0]>Q(22,100) and upper(t1)<Q(20,100)
    assert y(Q(121,10),a)[0]>Q(205,1000) and upper(Q(119,10))<Q(217,1000)
    ell=Q(4,10**5)
    assert Q(8,1000)*v**2<Q(25,1000)*ell**2
    assert ell+3*160*v/384+v**2<Q(1,10**4)
    print("PASS calculator search and local derivative at bracket endpoints")
    # bridge to high k and contact-shape comparison at k=384
    assert Q(2,10**6)-Q(2,10**4)**2/Q(1,10)>0
    assert Q(71994,1000)+5700*v<Q(721,10)
    assert Q(721,10)<Q(7286,100)
    print("PASS overlap and density probes")
    # Rounding t to an integer length. All minimizers are interior.
    assert 160*v/384<Q(1,10**4)
    assert Q(1,10**4)/Q(49,100)>Q(2,10**4)
    assert Q(49,100)*160*v/384<Q(1,10**5)
    assert Q(49,200)*160**2<10000
    assert 10000*v*v/384<Q(1,100)
    assert 10000*(v/384)**2<Q(3,10**7)
    assert 10000*v*v*Q(385,384)<Q(1,100)
    assert 20_000_000*v*v*Q(385,384)<1
    assert Q(20_000_000,384**2)<136 and Q(100000,114**2)<136
    assert 70*2*381288>2_000_000*2+136
    assert Q(1,10**4)/384+Q(1,100)<Q(1,4)
    assert Q(19,100)/Q(4,1000)>47 and Q(102,100)/Q(5,10000)==2040
    print("PASS rounding error and strict increase for p, k")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify()
