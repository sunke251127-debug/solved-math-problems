"""Rational side conditions in the large-tilt estimate and long-strip proof."""
from fractions import Fraction as Q
from strip_bounds import expneg, expup, long_bounds, short_bounds
from math import factorial


def short():
    short_bounds(2623, 73, Q(208,100), 94, 186, 73)
    print("PASS short: p>=2623, k>=100, n/k<=p/94, K split at 10^20")
def middle():
    # binomial approximation k=12..239, n/k <= p/17
    h=Q(22*17,12)
    assert h>31
    q=73*h*h*expneg(h*(1-Q(2,2623)))
    assert q<Q(3,10**9)
    assert 8*27*2*241*q<Q(4,10**4)
    assert 241*expneg(h)<Q(4,10**4)
    err = Q(4,10**4)
    assert 0 < err < 1
    assert (1-Q(17,10*239))*(1+err)**2 < Q(240,241)*(1-err)**2
    for k in range(12,240):
        assert Q((2*k+1)*2*k,(2*k+2)*(2*k+3))<1-Q(17,10*k)
        assert Q(k,18)+Q(k+1,2623)<Q(k,17)
    for d in range(6,482):
        a=[1,0,0,0]
        for i in range(1+d%2,d,2):
            for j in range(3,0,-1):a[j]+=a[j-1]*i*i
        assert Q(a[3]*factorial(d-6),64*factorial(d))<Q(d+1,24)**3
    print("PASS middle: sparse-score edge and sixth derivative coefficients")
def long():
    v=Q(1,2623)
    long_bounds(v, Q(6,1000))
    C=Q(3,4)
    delta=Q(23,25)*(Q(1,2)-C/3+C*C/8-C**3/30)
    assert delta/(1+3*v)-Q(1,10)>Q(17,100)
    assert Q(13,10)*4*73*v*expup(Q(52,100)*200*v)<Q(17,100)
    theta = Q(89,100)
    assert 0 < theta < 1
    assert 73*(1-theta)**2 < theta
    assert 1+theta < 2*(1-theta**201)
    assert theta*expup(Q(52,100)*v) < Q(9,10)
    assert Q(13,10)*200*201*v*4*Q(9,10)**200<Q(17,100)
    print("PASS long: p>=2623, lambda<=73, u>=5r/2+4")
if __name__=="__main__":short();middle();long()
