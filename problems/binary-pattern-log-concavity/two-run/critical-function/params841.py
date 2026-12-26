"""Shared bounds for the seven-or-more family. See 02-seventh.md."""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
from tails import E
import range131 as core

CAP=841
CUTOFF=240
def init():
    core.CAP=CAP
    core.init()
    assert core.base.CAP==CAP
def span(p):
    return {7:3,8:5,9:6}.get(p,p-2)

def params(p):
    assert 7<=p<CUTOFF
    if p<=19:return {7:(12,18,45),8:(12,18,30),9:(12,20,20),10:(12,22,10),11:(14,24,0),
            12:(16,34,-10),13:(16,34,-25),14:(14,32,-38),15:(14,30,-50),16:(12,24,-65),
            17:(10,24,-75),18:(10,20,-85),19:(10,20,-95)}[p]
    if p<=25:return (10,20,-100)
    if p<=28:return (8,20,-100)
    if p<=33:return (8,18,-100)
    if p<=35:return (6,16,-100)
    if p<=39:return (6,14,-100)
    if p<=49:return (6,12,-100)
    if p<=62:return (4,10,-100)
    if p<80:return (4,8,-100)
    if p<110:return (3,6,-100)
    if p<160:return (3,6,0)
    return (3,4,0)
def tails(p,r):
    v=Q(CAP,p*p)
    w=Q(2*CAP,p*(p-1))
    if r<=2*w:return False
    val=lambda i,x:E(i,x) if p<CUTOFF else x**i
    for t in (r,r+1):
        if (12*p*t*(t+1)+2)*(p+CAP+1)*val(t,v)>=Q(1,1000):return False
    return 2*p*(r+1)*(r+2)*(Q(p,2*(p-1))+1/(4*w))*val(r,w)<Q(4,5000)

@lru_cache(None)
def start(p):
    assert p>=7
    if p>=CUTOFF:return 9
    return next(r for r in range(9,201,2) if tails(p,r))

if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    init()
    last=None
    for p in range(7,241):
        r=start(p)
        assert tails(p,r)
        if p<240:
            H,B,a=params(p)
            assert 2*H<=r-2 and -100<=a<=100 and B>=4 and B%2==0,(p,H,B,a,r)
        if r!=last:print("from",p,"R0",r)
        last=r
    assert start(240)==9 and 11*Q(1682,240*239)<9
    print("PASS 841 tails")
