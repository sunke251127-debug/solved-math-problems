"""Filter actual switch candidates by all constant-middle centers at the odd root."""
from fractions import Fraction as Q
from math import comb
from critical import bracket,sign
from flat_cutoff import line,selected,factors
from flat import ok
from tails354 import odd

def rows(p,k):
    if p==3:return [k] if k>=24+7*(k%2) else []
    if p in (4,5) and k>=8:return [k]
    if p==6:return [k] if 4<=k<=14 else []
    return selected(p,k)
def check():
    win=[]
    for p in range(3,8):
        for k in range(1,100):
            j=k+1-k%2
            if j<=p or not rows(p,k):continue
            lo,hi=bracket(p,j+1,5)
            assert sign(p,j+1,lo)>0>=sign(p,j+1,hi)
            assert odd(p,j,lo)<Q(k+1,k+2)
            for s in rows(p,k):
                a,b=line(max(5,p),s)
                if a-b*lo<odd(p,j,hi):
                    win.append((p,k,s))
                else:assert a-b*hi>odd(p,j,lo),(p,k,s)
    print('strictly below the odd branch',win)
    assert sorted(set((p,k) for p,k,s in win))==[(5,k) for k in [*range(6,23),24]]+[(6,k) for k in [6,7,8]]
    for k,v in [(22,-1599),(23,17),(24,-702),(25,891)]:
        j=k+1-k%2
        lo,hi=bracket(5,j+1,8)
        a,b=line(5,k)
        assert Q(v,1000)<a-b*hi-odd(5,j,lo)<=a-b*lo-odd(5,j,hi)<Q(v+1,1000)
        print('K',k,'difference in thousandths',v,v+1)
    def gap(k):
        a,b,d=factors(5,k)
        return 2*(a-d)-3*k*k*b
    assert ok([gap(100+i) for i in range(7)])
    # Bound exp(21/5) by Taylor terms through degree 18 and a geometric tail.
    a=Q(21,5); term=tot=Q(1)
    for i in range(1,19):
        term*=a/i
        tot+=term
    assert tot+term*a/19/(1-a/20)<68
    assert Q(102,100)**2*25/6<Q(21,10)**2
    print('PASS all K, 21 obstructed pairs')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    check()
