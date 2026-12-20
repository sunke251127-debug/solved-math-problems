"""Rational verification of the tail losses in column_high.cpp, r>=48, H<=1.56."""
from fractions import Fraction as F
from tail_bounds import expneg,sqrt_upper,atan
from column_bounds import upper

def main():
    z=F("1.57");r=48;H=F("1.56");h=F(10,24)
    x=expneg(H)
    # lower bound on x for estimates using G-H, omega
    xmin=1/upper(H)
    g=H*xmin/(1-xmin)
    assert g>F(".41")
    om=H*H*xmin/(1-xmin)**2
    assert om>F(".819")
    assert expneg_exp(F(".4"))<F(".85")
    assert F(".4")*(4+F(1,24))+F(".75") < F(".15")*48
    def beta(t):
        e = expneg(t)
        assert 0 < e < 1
        return F(4*z*t*t*e, ((1-e)*F(".41"))**2)
    t=24*H
    assert (2/(1-x)+beta(t)*t/(4*H))*F(49,48)<F("2.6")
    assert 2/(1-x)+beta(t)*t/(4*H)+F("1.25")/(48*H)<F("2.6")
    assert beta(10)<F(".17") and F(".92")**2*F("1.17")<1
    assert (100*expneg(10))/(1-expneg(10))**2<F(".005")
    assert om+F(".92")*(om-F(".005"))>F("1.48")
    assert beta(48)<F(2,10**16)
    assert beta(48)*48**4<F(1,10**6)
    assert beta(48)*48**2<F(1,10**9)
    assert 48*expneg(48)/(1-expneg(48))<F(1,10**15)
    assert 48**2*expneg(48)/(1-expneg(48))**2<F(1,10**15)
    print('PASS saddle and exterior t>=48')
    a=F(".69");b=F("4.75");c=F(".52")
    assert b*b<a*a*r
    pi=16*atan(F(1,5))[1]-4*atan(F(1,239))[0]
    for fast in (0,1):
        k=H if fast else h
        W=om if fast else 1-h*h/12
        vs=[a,1,F(3,2) if fast else 2]
        cs=list(map(F,[".64",".47",".32"] if fast else [".96",".89",".38"]))
        for u,d in zip(vs[1:],cs):
            assert W*(1-(k*u)**2/24)**2>d
        assert 4*W/pi**2>cs[-1]
        if fast:
            assert (cs[0]-F(".005"))/(2*(1+cs[0]*a*a))*F(".92")>F(".19")
            for u,d in zip(vs[1:],cs[1:]):
                assert (1+F(".005")*u*u)/(1+d*u*u)<(1-F(".18")*a*a/F(".92"))**2
        rate=F(".46") if fast else F(".39")
        assert cs[0]/(2+cs[0]*a*a)+fast*F(".19")>rate
        def gaussian(p,B):
            E=expneg(p*b*b);J=E/(2*p*b)
            return c*J+B*(b*E+J)/(2*p)
        assert pi/(4*rate)<F(3,2)**2
        e1=5*r*(1+F("1.02")*(1+1/F(".28"))/2)*F(".68")**(r-1)*F(3,2)
        e2=(3 if fast else 5)*gaussian(rate,F("1.02")*(14 if fast else 8))
        e3=2*(2*r+c)*sqrt_upper(F(r))/(r-3)*sum(
             sqrt_upper((1+d*u*u)**(3-r),10**24)/(u*d) for u,d in zip(vs,cs))
        if fast:e3*=expneg(F(".18")*a*a*(r-2))
        print('fast' if fast else 'slow','micro-units',*[-(-u*10**6//1) for u in (e1,e2,e3)])
        assert e1+e2+e3<F(".014" if fast else ".054")
    print('PASS all high-column tail budgets')
def expneg_exp(t):
    x=expneg(t)
    return t*x/(1-x)
if __name__=="__main__":main()
