"""Shared bounds for the six-or-more family. See 02-sixth.md."""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
from tails import E
import range131 as core

CAP=435
CUTOFF=180
def init():
    core.CAP=CAP
    core.init()
    assert core.base.CAP==CAP
def params(p):
    assert 6<=p<CUTOFF
    if p<15:return {6:(14,18,85),7:(12,16,85),8:(12,20,80),9:(12,30,70),10:(12,30,55),
                    11:(12,26,41),12:(10,24,28),13:(10,22,16),14:(8,20,5)}[p]
    if p<=17:return (8,20,0)
    if p<=22:return (10,20,0)
    if p<=28:return (8,18,0)
    if p<40:return (6,14,0)
    if p<50:return (4,10,0)
    if p<75:return (4,8,0)
    return (3,6,0)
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
    assert p>=6
    if p>=CUTOFF:return 9
    return next(r for r in range(9,201,2) if tails(p,r))

if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    init()
    last=None
    for p in range(6,181):
        r=start(p)
        assert tails(p,r)
        if p<180:
            H,B,a=params(p)
            assert 2*H<=r-2 and 0<=a<=100 and B>=6 and B%2==0,(p,H,B,a,r)
        if r!=last:print("from",p,"R0",r)
        last=r
    assert start(180)==9 and 11*Q(870,180*179)<9
    print("PASS 435 tails")
