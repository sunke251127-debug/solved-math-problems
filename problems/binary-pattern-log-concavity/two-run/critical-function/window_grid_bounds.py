"""Low column spline constants and binomial edge. Strict rational bounds."""
from fractions import Fraction as F
from math import factorial
from medium_tails import expneg
def main():
    for d in range(6,194):
        e=[F(1),0,0,0]
        for i in range(1+d%2,d,2):
            for j in range(3,0,-1):e[j]+=F(i*i,4)*e[j-1]
        assert e[3]*factorial(d-6)/factorial(d)==F((d+1)*(35*d*d+112*d+93),2903040)
    print('PASS 188 sixth derivative coefficients')
    h=F(22*17,12)
    eta=97*h*h*expneg((1-F(2,251))*h)
    d=F(1,2000)
    assert eta<F(36,10**10) and 8*27*2*241*eta<d
    assert 241*expneg(h)<d
    for k in range(12,240):
        assert 27**2>3*k
        assert F(2*k*(2*k+1),(2*k+2)*(2*k+3))<1-F(17,10*k)
        assert (1-F(17,10*k))*((1+d)/(1-d))**2<F(k+1,k+2)
    assert F(1,19)+F(1,251)<F(1,17)
    assert F(3*96+6,251)<2
    print('PASS short edge all 12 <= k <= 239, p >= 251')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
