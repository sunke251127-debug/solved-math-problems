"""Rational checks for the large-score cutoffs and large-p monotonicity."""
from fractions import Fraction as F
from finite import R0, CAP
from regular import TABLE, C

def E(r,t):
    u=v=F(1)
    for _ in range(r):u,v=v,v+t*u
    return t**r/u**2

def verify():
    assert CAP==35 and C==1000
    assert set(TABLE)==set(range(3,32))
    assert R0[2:]==[73,63,45,35,29,25,21,19,17,17,15,15,13,13,13,13]
    for p in range(2,41):
        r0=R0[p] if p<len(R0) else 9
        delta=F(1,2) if p==2 else F(1,C)
        v=F(CAP,p*p)
        w=F(2*CAP,p*(p-1))
        assert r0%2 and 2*w<r0 and 2*v<r0
        for r in [r0,r0+1]:
            B=(p+36)*(E(r,v) if p<40 else v**r)
            assert (12*p*r*(r+1)+2)*B<delta,('long',p,r)
        H=(F(p,2*(p-1))+1/(4*w))*(E(r0,w) if p<40 else w**r0)
        assert 2*p*(r0+1)*(r0+2)*H<F(4,5)*delta,('short',p)
    assert 142*142*141>=140*(142*142+35)
    assert F(70,40*39)*11<9
    print('Long and short string inequalities passed.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    verify()
