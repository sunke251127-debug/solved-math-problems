"""Independent raw counts at the two onset roots, last actual p and both bad-length boundaries."""
from fractions import Fraction as Q
from finite import row,choose
from check_zeta_value import homogeneous
from layers import cap,active,layer,last_layer,reference,finite
from zeta_value import interval

def raw(p,k,n,z):
    rows=[row(i+1,i,n-1,p,1) for i in (k-1,k,k+1)]
    x,y,t=[homogeneous(a,z,k) for a in rows]
    choose.cache_clear()
    assert y>0
    return (k+1)*(1-Q(x*t,y*y))

def D(P,k,z):
    assert k%2==0
    a,b=Q(1),Q(P)
    for _ in range(k):a,b=b,P*b+z*a
    return min(Q(k+1,k+2),Q(k+2,k+3)*(1-(k+2)*z**(k+1)/b**2))

def visit(P,k,prev):
    h=cap(P)
    r=finite(P,10,k)
    assert prev<r.lo<r.hi<h
    for n in r.lengths:
        for z,flag in [(r.lo,True),(r.hi,False)]:
            assert D(P,k,z)==reference(P,k,z)
            assert (raw(P,k,n,z)>D(P,k,z))==flag
    d=D(P,k,h)
    assert d==reference(P,k,h)
    g,w,b=layer(P,k,h)
    assert w and b and g<d
    assert raw(P,k,w[0]-1,h)>g and raw(P,k,w[-1]+1,h)>g
    for n in w:assert raw(P,k,n,h)==g
    a,c=b
    assert raw(P,k,a-1,h)>=d>raw(P,k,a,h)
    assert raw(P,k,c+1,h)>=d>raw(P,k,c,h)
    last=last_layer(P,k,h)
    assert last>=P
    if last>P:
        g1,w1,_=layer(P,k,h,last,lengths=False)
        assert g<g1==raw(last,k,w1[0],h)<d
    assert not layer(P,k,h,last+1,lengths=False)[1]
    if P==20000000 and k==114:
        assert (w,b,last)==((485839444,),(485726734,485952193),20000009)
        for p in range(P,last+1):
            a,t,_=layer(P,k,h,p,lengths=False)
            assert g<=a==raw(p,k,t[0],h)<d
        # Check the next layer by independently minimizing over a short interval.
        q=last+1
        n=round(Q("24.29197285503699")*q+16)
        vals=[raw(q,k,i,h) for i in range(n-36,n+8)]
        assert min(vals)>d and min(vals)<min(vals[0],vals[-1])
    if P==381289:
        z=Q(10198583494458)
        assert bool(layer(P,k,z)[2])==(k==114)
    print(P,k,*interval(r.lo,r.hi,9),*r.lengths,"cap winner",*w,"bad range",*b,"last p",last,flush=True)
    return r.hi
def main():
    for P in [2623,2624,2792,2793,372912,372913,381288,381289,20000000]:
        a=0
        for k in active(P):a=visit(P,k,a)
    for P in [10**16,10**30]:
        k=116
        r=finite(P,12,k)
        for n in r.lengths:
            assert raw(P,k,n,r.lo)>D(P,k,r.lo)
            assert raw(P,k,n,r.hi)<=D(P,k,r.hi)
        print("branch 116",P,*interval(r.lo,r.hi,12),*r.lengths,flush=True)
    assert list(map(Q,interval(Q(-12345,1000),Q(-12341,1000),2)))==[Q("-12.35"),Q("-12.34")]
    print("PASS starts, both sides of length ranges, cap, large 116 roots")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main()
