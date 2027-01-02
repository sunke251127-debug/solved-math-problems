"""Verification on the unbounded half of the second cutoff plateau, p>=381289.
Rebuilds the polynomials from the defining rows. All bounds are rational.
"""
from fractions import Fraction as Q
from math import comb
import edge_jet as e
import medium_jet as m
from itertools import accumulate
from medium_order import O,P
from medium_curves import Z,horner,curve

def near_118(rebuild=True):
    v=Q(1,381289)
    assert P*v<Q(1,100)
    assert Q("70.136221")+77*v+301000*v**2<Q("70.14")
    # y=2400*w/P corresponds to lambda=70.14+5400v.
    f,n,E=(m.make(118) if rebuild else m.read(118))
    x,_=curve(118)
    y=[0,Q(2400,P)]+[0]*7
    def bound(g,unit,err):
        z,r=horner(g,unit,err,x,y)
        b=r+sum(Q(abs(c),100**i*Z) for i,c in enumerate(z) if i)
        return Q(z[0],Z)-b,Q(z[0],Z)+b
    L,_=bound(f,n,E[0])
    a,b=bound(e.plus((5,e.diff(f,0)),(-12,f)),5*n,5*E[1]+12*E[0])
    d=max(map(abs,(a,b)))
    print("118: lower f, upper abs(fx-2.4f) units 1e-14",L*10**14//1,-(-d*10**14//1))
    assert L>0 and L*Q(2,10**9)>4*d*d

def ref_114():
    # x=(u-24.292)/0.1, y=(lambda-70.14)/0.02, w=v/0.0000027
    # G > .9908. Exact row truncations and absolute majorants.
    k=114
    assert O(113,Q("70.125"))<Q("0.9908")
    assert Q(27,10**7)>Q(1,381289)
    assert Q("70.136221")+Q(5477,381289)+Q(301000,381289**2)<Q("70.151")
    e.M=32;e.D=10**8;e.V=270;e.R=8;e.stir.cache_clear()
    B=e.rows(k,2429200000,7014000000,10**7,2*10**6)
    d=B[1][0][e.O]
    assert d>0
    # With exact multiplication after coefficient rounding, the constant scaling is positive.
    # Dividing each factor by d, floor the retained coefficients to 200 bits.
    S=2**200
    a,b,c=[{i:t*S//d for i,t in r.items()} for r,_ in B]
    assert max(map(e.norm,(a,b,c)))<10**4*S
    l=(k+1)*10000
    f=e.plus((l-9908,e.mult(b,b)),(-l,e.mult(a,c)))
    main=Q((l-9908)*B[1][1]**2+l*B[0][1]*B[2][1],l*d*d)
    err=Q(4*comb(e.M+3,3)*10001,S)+main/e.R**(e.M+1)
    # Both halves of the x interval in degree-M Bernstein form.
    # All positive-degree terms in y by absolute values, then prefix sums in w.
    def cert(sign):
        low=100
        for i in range(e.M+1):
            row={}
            for (u,y,w),coef in f.items():
                if u<=i:
                    row[y,w]=row.get((y,w),0)+coef*sign**u*comb(e.M-u,i-u)
            v=min(accumulate(row.get((0,h),0)-sum(abs(row.get((j,h),0)) for j in range(1,e.M-h+1)) for h in range(e.M+1)))
            low=min(low,Q(v,l*S*S*comb(e.M,i)))
        return low-err
    lo=min(cert(1),cert(-1))
    print("114: lower residual against 0.9908, truncation error in 1e-14",lo*10**14//1,-(-err*10**14//1))
    assert lo>0
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    near_118()
    ref_114()
    print("PASS secondary plateau")
