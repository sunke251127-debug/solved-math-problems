"""Strict column comparison for p>=24, the analytic estimates in 03-column-*.md."""
from fractions import Fraction as F
from math import factorial
from tail_bounds import expneg,sqrt_upper
from medium_small import expup
def upper(t):
    assert 0<=t<=2
    return expup(F(t)/2)**2
def mass():
    v=F(1,24);z=F("1.57");b=F(".46")
    assert 0 < b < 1 and z > 0
    assert z * (1-b)**2 < b
    assert (1+b)**2 * (z+v*(1+v)) < F("2.2") * (1-b**12)**2 * z
    C=F("2.2")*b**11
    assert C<F(".0005")
    r=48
    assert F("2.2")*b**r*r<F(1,1000) and b*(r+1)<r
    d=F(".52")
    # (1+d/r)^2 * (1-1/(1000r)) > r/(r-1).
    assert 2*d-F(1,1000)*(1+d/r)**2>F(r,r-1)
    print("PASS mass, relative reference, AM-GM constants")
def long():
    v=F(1,24);q=F("1.358");h=F(3,4)
    ch=sum(h**j/factorial(j) for j in range(0,10,2))+2*h**10/factorial(10)
    assert F(7,5)-v>q and 1/q<h
    assert ch/6+v*v*upper(h)<F(2,9) and ch/12<F(1,9)
    assert F(1,9)/(1-1/(18*q*q))<F(1,8)
    assert 1/(8*q*q)<F(2,25) and 1/(8*q)<F(1,10)
    assert upper(h)<3
    delta=F(23,25)*(F(1,2)-h/3+h*h/8-h**3/30)/(1+3*v)-F(1,10)
    assert delta>F(".15")
    r=11
    assert 1/(1-v*F(2,5))<F("1.02")
    assert 1/(1-((1+v)/2+v)*F(2,5))<F("1.4")
    A=F("1.02")*r*(r+1)
    B=F("1.4")*(r+1)*(1+r*v)*upper(F(".56")*(1+r*v))
    assert F("2.2")*F(".46")**r*(A+B)<F(".09")
    assert (r+2)*F(".46")*upper(F(".56")*v)<r
    assert F(".15")*(1-F(".0005")-F(".09")/(F(5,2)*r))>F(".09")
    print("PASS long rows, r>=11")
def middle():
    for k in range(11,48):
        assert F(k,13)+F(k+1,320)<F(k,12)
        h=24*F(k-1,k)
        # p>=320, X=1-m/n, m/n>=h/p
        eta=F("1.57")*h*h*expneg(h*(1-F(2,320)))
        assert (k+2)*eta<F(1,2)
        off=max(8*sqrt_upper(F(2*k+3))*2*(k+2)*eta,(k+2)*expneg(h))
        assert F(2*k*(2*k+1),(2*k+2)*(2*k+3))*(1+off)**2 < F(k,k+1)*F(1999,2000)*(1-off)**2
    for d in range(6,99):
        a=[1,0,0,0]
        for i in range(1+d%2,d,2):
            for j in range(3,0,-1):a[j]+=a[j-1]*i*i
        assert F(a[3]*factorial(d-6),64*factorial(d))<F(d+1,24)**3
    print("PASS middle 11..47 sparse short edge")
def short():
    z=F("1.57")
    x=F(".24");a=F(".2");p=24
    u=x*upper(a)
    assert u<F(".294") and u*F(p+1,p)**2<1
    assert u**p/x**2<F(3,10**12)
    assert z*p*p*u**(p-2)*(1+u)**2/((1-u**p)*x)**2<F(6,10**8)
    assert (2-F(5,10**6))/(1-x)>F(13,5)
    assert (1+x)/3+F(1,10**6)/(a**3*(1-F(".16")/a))<F(".42")
    k=48
    assert 1-(2-F(2,k))*F(5,13)<F(1,4)
    # near-edge pure binomial transfer
    assert (1+F(1,10**5))*5000+2<5010
    ee=z*p*p*F(1,4)**(p-4)*5010**2
    assert ee<F(".022")
    assert (1+F(2,k))*ee/(1-(1+F(2,k))*ee/k)<F(".025")
    assert (1+F(2,k))*F(1,4)**(p-2)*5010**2<F(".001")
    assert (8*k+6)*k>F("1.85")*(2*k+2)*(2*k+3)
    assert 8>F("1.85")*4 and 16*k+6>F("1.85")*(8*k+10)
    # (1-.001/k)^2(1-1.001/k) > (1-1.85/k)(1+.025/k)^2
    assert F("1.003")+F(".05")+F(".025")**2/k<F("1.85")
    # analytic range B=kx>=5000
    h=F(".16")
    assert F(".42")/70<F(".0061")
    assert F(".00001")+F(".42")*h<F(".07")
    assert 2+F(5,10**6)*x*x+F("1.08")*x*h<F("2.05")
    assert F("2.05")**4*F(".05")<F(".9")
    assert (F("2.05")*h)**2/(5*6)<F(1,6)
    assert F("2.025")*(F(5,10**6)*x*x+F("1.08")*x*h)+F(".9")*h*h+F("2.1")*F(".52")*x/5000<F(".12")
    assert (1+x)/70<F(".018")
    # integrated error, absolute moments for exp(-.93 w^2)
    q=F(".93")
    moments=[F(1),1/(2*q)]
    for i in range(2,6):moments.append((i-1)*moments[i-2]/(2*q))
    err=F(".121")*moments[2]+sum(b*(2*moments[j+2]+F(".13")*moments[j])
            for j,b in enumerate(map(F,[".00002",".019",".00002",".0062"])))
    assert err<F(".14")
    t=5000*h*h
    assert F(18*5000,11)*expneg(F(".18")*t)<F(1,10**5)
    assert F(2,5)/2*(1-F(2,5000))/(1+F(".4")*h*h)>F(".18")
    print("PASS 2.6 edge, elementary binomial and integral estimates")
if __name__=="__main__":
    mass();long();middle();short()
