"""Rational brackets for the alternating linear terms of the flat-center thresholds."""
from scales import Interval as I, F, exp_bound
def work(P):
    def vals(a):
        E=I(exp_bound(2*a.l).l,exp_bound(2*a.r).r)
        assert E.l > 1
        R = 4 * E * ((E-1)**2).inverse()
        lam=P*P/(4*a*a)
        C=(E+1)/(E-1)
        return F(5,6)-lam/2+R,lam,a*C*R,R
    l=F(1,4);r=F(2)
    for _ in range(75):
        t=(l+r)/2
        x=vals(I(t))[0]
        if x.r<0:l=t
        elif x.l>0:r=t
        else:raise AssertionError('refine')
    assert vals(I(l))[0].r<0<vals(I(r))[0].l
    _,b,h,R=vals(I(l,r))
    a=F(1,2)-h/b
    assert a.l>0
    odd=(F(1,6)+b*F(11,4)-2*h)/a
    even=odd+(R-2*h)/a
    plus=2*b+even-odd
    assert even.r<odd.l
    assert (plus.r<0 if P==3 else plus.l>0)
    print('P',P,'intervals in units 1e-12: quadratic, odd linear, even linear, odd to even increment')
    for x in (b,odd,even,plus):print(x.bounds(12))
if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    for p in (3,4,5):work(p)
    print("PASS all three asymptotic comparisons")
