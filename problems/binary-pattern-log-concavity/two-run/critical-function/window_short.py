"""Short-string comparison. No floating-point tests."""
from fractions import Fraction as F
from column_bounds import upper
from medium_tails import expneg
import column_bounds

def short_large():
    # Same estimates as column_bounds.short, with stronger activity and longer motifs.
    x=F(".24");a=F(".2");p=30
    z=F(1006)
    u=x*upper(a)
    assert u<F(".294") and u*F(p+1,p)**2<1
    assert u**p/x**2<F(3,10**12)
    assert z*p*p*u**(p-2)*(1+u)**2/((1-u**p)*x)**2<F(6,10**8)
    assert z*p*p*F(1,4)**(p-4)*5010**2<F(".022")
    assert (1+F(2,48))*F(1,4)**(p-2)*5010**2<F(".001")
    column_bounds.short()
    print('PASS p>=30, k>=160, n/k<=2.6')

def edge(mid=False):
    x=F(".12" if mid else ".02");a=F(".14")
    u=x*upper(a)
    assert u<F(".14") and u*F(10,9)**2<1
    X=F(".12" if mid else ".021")
    for p,z in ([(17,1006*17**2)] if mid else [(8,4330),(9,1006*81)]):
        b=z*u**(p-2)*(1+u)**2/((1-u**p)*x)**2
        assert b<F(".00169") and u**p/x**2<F(1,10**8)
        assert z*X**(p-3)<F(".000018")
    # Analytic branch: A=(sqrt(1+4q)-1)/2, |A|<=b x^2/(1-4bx^2).
    b=F(".00169")
    d=b/(1-4*b*x*x)
    assert d+F(1,10**8)*(1+d*x*x)<F(".0017")
    assert d/(1-d*x*x)<F(".0017")
    assert F(".0017")/(1-F(".0017")*x*x)<F(".0018")
    c=F(".0018")
    assert c/a<F(".013") and 2*c/a**2<F(".184")
    assert (1+x)/3+c*x/a**3<F(".453")
    assert (2-F(".013")*x*x)/(1-x)>F("2.26" if mid else "2.04")
    assert F(".092")*x<F(".012")
    assert 1-F(1598,800)/F("2.26" if mid else "2.04")<X
    # B<=100
    assert (1+F(".013")*x)*100+1<F("101.2")
    assert F("101.2")**2*F(".000018")<F(".185")
    assert F(10,3)/F("2.26" if mid else "2.04")>F("1.47")
    assert F("1.47")-2*F("1.003")*(F(".185")+2*F("101.2")**2*X**7)>F("1.05")
    print('PASS small p, branch and binomial comparison')
    h=F(".6")
    assert (1-h*h/24)**2/(1+x*h*h/2)-F(".092")*x>F(".93")
    assert F(4)/(F(22,7)**2*(1+2*x/(1-x)**2))-F(".092")*x>F(".29")
    assert F(".0017")*x*x<F(25,10**6)
    assert (1+F(".00003"))**3/(1-F(".00003"))**3-1<F(".0002")
    assert (1+x)/10<F(".113")
    a=F(".013")*x*x
    m=1+F(".012")
    assert 2+a+m*x*F(22,7)/(1-x)<F("2.44")
    c=F("1.0006")
    f=c*F("2.44")*upper(m*x*h*h)
    assert f*a+F(".0012")<F(".002")
    assert f*m*x/10<F(".032")
    assert c*F(2,300)<F(".0067")
    assert F("2.44")**2/2*c*upper(m*x*(F(22,7)/(1-x))**2)<F("15")
    q=F(".93")
    moments=[F(1),1/(2*q)]
    for i in range(2,6):moments.append((i-1)*moments[i-2]/(2*q))
    err=F("1.001")*sum(b*moments[j+2] for j,b in enumerate(map(F,[".002",".032",".0067"])))+sum(
        b*(2*moments[j+2]+F(".06")*moments[j]) for j,b in enumerate(map(F,[".0002",".113",".01104",".0453"])))
    assert err<F(".36")
    # From 6 use 18 w^2 for both integrands together, then w^2 <= w^3/6.
    q=F(".29")
    assert 3*expneg(q*36)*(36+1/q)/(2*q)<F(".006")
    assert F(314,100)*F(".94")**2>4*F(".83")**2
    print('PASS B>=100, real-axis integral, total errors <.367')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    short_large()
    edge()
    edge(True)
