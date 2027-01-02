"""Cut off all possible infinite-length first contacts for the tail of score cutoffs."""
from fractions import Fraction as Q
from critical import sign,critical

LAST=[13025,5783,3541,2479,1869,1477,1205,1009,859,741,649,573,
      509,455,411,371,337,307,281,257,237,219,201,185,171,157,
      145,133,123,113,101,91,81,67]

def main():
    # Enclose the previously proved minimum interior onset using a slightly larger box.
    lo,hi=Q(1187190),Q(1187191)
    assert Q(1187190198,1000)>lo and Q(1187190207,1000)<hi
    assert len(LAST)==34
    assert sum([9,57,689]+LAST[3:])==16568
    for p,j in enumerate(LAST,1):
        assert j%2 and j>p
        assert sign(p,j+1,lo)<0
        assert sign(p,j+3,hi)>0
        bound=min(j,[9,57,689][p-1]) if p<=3 else j
        print(p,j,bound,flush=True)
    j,(l,u)=critical(35)
    assert l>1302690 and u<1302691 and l>hi
    print('first larger odd threshold at P=35',j,l,u)
    p=55
    h=Q(62,5)
    e=Q(871,1000)
    x=1-h/p
    r=x**p
    a=1-h*r/(1-r)
    b=h/2-a
    m=1+a+b*(1-e)
    n=x+e*(x-h*h*r/(1-r)**2)+b*b*e*(1-e*e)
    w=(1-e*e)*(1-r)**2/(4*e*e*h*h*x**(p-2))
    assert n-m*m>Q(4,10000) and w<393 and w*p*p<1188400
    assert hi<393*55**2 and 393*35**2<l
    print('PASS interior vs odd barriers and all 34 final odd indices')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
