"""Exact checks for the extension to p>=3 with the weight bound 95."""
from fractions import Fraction as F
from math import comb
from range95 import CAP, start, horner, S
from tails import E
from regular import C

def verify():
    assert CAP==95 and C==1000
    x=F(9440392682316985836458,10**20)
    assert horner(S,x)<0<horner(S,x+F(1,10**20))
    for p in range(3,51):
        r0=start(p)
        delta=F(1,C)
        v=F(CAP,p*p)
        w=F(2*CAP,p*(p-1))
        assert r0%2 and 2*w<r0 and 2*v<r0
        for r in [r0,r0+1]:
            B=(p+96)*(E(r,v) if p<50 else v**r)
            assert (12*p*r*(r+1)+2)*B<delta,('long',p,r)
        H=(F(p,2*(p-1))+1/(4*w))*(E(r0,w) if p<50 else w**r0)
        assert 2*p*(r0+1)*(r0+2)*H<F(4,5)*delta,('short',p)
    assert F(190,50*49)*11<9
    assert 4*(41-2)*comb(41,3)>=4*CAP*41**2
    assert 5*(2025-210-10*95)>2025
    print('Exact root bracket and all tail inequalities passed.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    verify()
