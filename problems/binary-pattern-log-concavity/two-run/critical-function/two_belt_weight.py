"""Column bounds used at tilt >= 6 for actual p=3,...,24."""
from fractions import Fraction as Q
from critical import critical
from two_search_band import edges, reverse, small_direct
from two_outer_limits import high, low


def main():
    for p in range(3,25):
        assert critical(p,6)[1][0]>Q(3,4)*p**4
    print("PASS safe minimum .75 p^4, 3..24")
    print("p A B reverse rectangles and factor (ppm), direct rectangles and factor (ppm)")
    for p in range(8,25):
        A=Q(1,10*p*p)
        B=400
        edges(p,193,A)
        r=reverse(p,193,A,B)
        d=small_direct(p,193,A,B,Q(0),Q(1))
        assert min(r[1],d[1])>=10**6
        print(p,A,B,*r,*d)
    x=192**2//4
    assert Q(4,25)*(1-Q(24**2,4*x))**2>Q(1,10)+Q(401,x)
    for t,m in [(194,62),(62,28),(28,26)]:
        s=Q(t,192)
        assert Q("25.011")*((high(s)+1/low(s))/2)**2<Q(".9999")*m
    print("PASS upper limit max(K,192)^2/4")


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main()
