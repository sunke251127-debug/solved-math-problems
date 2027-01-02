"""Rational bounds used in the P=1 continuation and its two integral checks."""
from fractions import Fraction as Q
from pathlib import Path

from axis_bridge import exp_pair, invroot, SCALE
from critical import critical

Z = 1187500


def lo(x):
    # Positive argument. Invert the lower bound to bound exp(-x) above.
    return exp_pair(Q(x)/16)[0]**16


def hi(x):
    return exp_pair(Q(x)/16)[1]**16


def main():
    # 15-axis.md. A tilted two-site block needs a moment bound of 3/5.
    f = hi(Q(".4"))
    assert f < Q("1.5")
    assert (f+1/lo(Q(".4")))/12+f/4 < Q(".6")
    assert Q(".3")/(1-Q(".3")/(2*Q("2.5")**2)) < Q(1,3)
    assert Q(1,3)/Q("2.5")**2 < Q(".06")
    assert Q(".94")/(2*f*(1+f/2)) > 1/(3*Q("2.5"))
    print("PASS tilt, mean shifts and Cassini comparison for p>P")
    assert Z > Q("1.015")*1160000
    assert Q(".49")**2*Q("4.06") < 1 and Q("18.8")**2 < 354
    assert 5*354**2 < Q(".03")*lo(Q(".98")*Q("18.8"))
    assert 5*40000**2 < Q("1e-7")*lo(196)
    assert Q(1160000,1160001)-Q("1e-7") > Q(".99999")
    assert Z < 393*55**2
    # Lower endpoints for the columns in two_tip_body.cpp.
    for p,r in ((8,4000),(10,9000),(15,30000),(25,100000)):
        assert critical(p,4)[1][0] > Q("1.015")*r
    a = {int(row.split()[0]):int(row.split()[-1]) for row in
         Path(__file__).with_name("window_contacts.txt").read_text(encoding="utf8").splitlines()}
    assert a[56] > 100000*Q("1.015")*1140000
    assert Q(".98")*1212000 > Z
    print("PASS reference, low-column cutoffs and common windows")
    # Mean and variance at the p=55 witness.
    t = Q("14.068")
    h = t/55
    zl,zh = exp_pair(h)
    el,eh = exp_pair(t)
    g0,g1 = h/(zh-1), h/(zl-1)
    omega = g0*(h+g0)
    b = t/2-g1-h+t/(eh-1)
    low,high = t*t*el/(eh-1)**2, t*t*eh/(el-1)**2
    lam = Q(Z,55**2)
    e0 = invroot(1+4*lam*high/g0**2)
    e1 = invroot(1+4*lam*low/g1**2)+Q(1,SCALE)
    assert 0<e0<e1<1 and b>0 and omega>high
    M = g1+h+t/2-b*e0
    V = omega+e0*(omega-high)+b*b*e0*(1-e1*e1)
    assert M**2 < Q(".99999")*V
    print("PASS p=55, z=1187500, density < 0.99999")
    body()
    edge()


def body():
    # 15-body.md. Cover the shifted saddle including the endpoints.
    assert 2/(1-1/lo(2)) + Q("5.5") < 8
    assert (Q(1,352)*8 < Q(".16")-1/lo(2))
    for p in range(10,55):
        t = 2*p if p>=30 else min(4*p,64)
        H = Q(t,p)
        u = 2/(1-1/lo(H))+Q(Z,p**2)*t**3*hi(t)/(lo(t)-1)**2*(hi(H)-1)**2/H**3
        ceiling = Q("2.04" if p<=16 else "2.26" if p<=29 else "2.6")
        assert u*Q(9001,9000) < ceiling,p
    for p,x,X,r in ((10,Q(".02"),Q(".021"),Q(".14")),
                    (17,Q(".12"),Q(".12"),Q(".14")),
                    (30,Q(".24"),Q(".25"),Q(".2"))):
        w = x*hi(r)
        assert w**p/x**2 < (Q(3,10**12) if p==30 else Q(1,10**8))
        b = Z*w**(p-2)*(1+w)**2/((1-w**p)*x)**2
        if p==30:
            assert b<Q("6e-8") and 5010**2*Z*X**(p-4)<Q(".022")
        else:
            assert b<Q(".00169") and Z*X**(p-3)<Q(".000018")
    print("PASS saddle positions and the inherited tiny-radius bounds")
    assert Q(1,hi(Q(".5"))) > Q(".6")
    assert 1+4*Q(Z,16)/Q(".6")**2 < 10**6
    assert 4*Z/lo(Q(".8")*22)/(1-1/lo(22))**2 < Q(".11")
    assert 4*Z/lo(Q(".795")*32)/(1-1/lo(32))**2 < Q(".00005")
    assert 4*Q(Z,32**2)*64**4*hi(64)/(lo(64)-1)**2/Q(".07")**2 < Q("1e-6")
    # Singularities and cancellation in the small complex disk.
    a = Q(".908")*Q(".976")-Q(".092")*Q(".024")
    assert 4*a/(Q("1.092")+Q("1.024"))**2 > Q(".76")
    assert (1-Q(".00038"))**2 > 1-Q(".00076")
    assert 1/(Q(".00038")*lo(Q(".99962"))) < 1000
    assert Q("2.01")*Q("1.25")*1000/Q(".88") + 500 < 4000
    print("PASS bulk quadrature with e>=0.001")


def edge():
    # 15-edge.md. The last small-radius bands and their corner cases.
    assert Q(".0002")**2*4*Z < Q(7,9)
    assert 4*Z < 4096**2
    assert Q(1,2**60)*10**18*Q(".16")<1
    for p in range(4,10):
        upper = 2*4/(1-Q(".16"))+Q("1.015")*(p-2)*16*Q(4,352)**(p-4)
        assert upper < (61 if p==4 else 15 if p==5 else 13)
    assert 1+4*Q("1.015")*352*Q(".16")**2 < Q(351,56)**2
    assert (1+3+5001*Q("3.5")**2)<250**2
    k = 352
    assert 1/lo(56)<Q(".92")**(k-1)
    assert 8192*80*k*Q(".92")**(k-1) < Q(".0001")
    start = 1+Q(".4")*32**2/k
    tail = 12*10**18*250*Q(k,32*2*175)/Q(".4")*start**(-175)
    assert tail < Q("1e-20")
    print("PASS edge, second root and far tail")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main()
