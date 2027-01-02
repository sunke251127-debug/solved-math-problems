"""Density witness over a full interval in x and 0 <= 1/P <= 1/250."""
from fractions import Fraction as Q
from math import isqrt

P = 250
SCALE = 10**14


def exp_pair(x):
    # x <= 20, all terms positive, truncate after degree 96
    assert 0 <= x <= 20
    term = total = Q(1)
    for j in range(1,97):
        term *= Q(x)/j
        total += term
    return floor_q(total), ceil_q(total+term*x/(97-x))


def floor_q(x):
    return Q(x*SCALE//1,SCALE)


def ceil_q(x):
    return -floor_q(-x)


def invroot(x):
    return Q(isqrt(SCALE*SCALE//x),SCALE)


def odd(j, x):
    a, b = Q(1), Q(1)
    for _ in range(1,j):
        a, b = b, b+x*a
    return Q(j+1,j+2)*(1-(j+1)*x**j/b**2)


def prove_density(t, left, right, cap, p=P):
    low, high = exp_pair(t)
    aa = floor_q(t/(high-1))
    al = floor_q(t*t*low/(high-1)**2)
    ah = ceil_q(t*t*high/(low-1)**2)

    def split(v0, v1, depth):
        h0, h1 = t*v0, t*v1
        g0 = 1-h1/2
        g1 = 1-h0/2+h1*h1/12
        s1 = 1+h1/2+h1*h1/12
        omega = 1-h1*h1/12
        emin = invroot(1+4*right*ah/g0**2)
        emax = invroot(1+4*left*al/g1**2)+Q(1,SCALE)
        b0 = t/2-s1+aa
        assert 0 < b0 and 0 < emin < emax < 1 and omega > ah
        f0 = min(e*(1-e*e) for e in (emin,emax))
        upper = s1+t/2-b0*emin
        lower = omega+emin*(omega-ah)+b0*b0*f0
        if upper**2 < cap*lower:
            return 1
        if not depth:
            raise ArithmeticError((left,right,t, float(cap), float(upper**2/lower)))
        mid = (v0+v1)/2
        return split(v0,mid,depth-1)+split(mid,v1,depth-1)

    return split(Q(0),Q(1,p),12)


def witness():
    total = 0
    for i in range(118*8,185*8):
        a, b = Q(i,8), Q(i+1,8)
        t = Q("12.582")+(a-118)*Q(".0078")
        target = floor_q(odd(125,b))
        assert target < Q(125,126)
        total += prove_density(t,a,b,target)
    print("PASS strict failure, x in [118,185], subintervals", 67*8, "boxes", total)
    a = 185*Q(P,P+1)**2
    count = prove_density(Q("13.1"),a,Q(185),Q(".94"))
    print("PASS all x >= 185 by varying p, Gamma < .94, boxes", count)


def references():
    # sigma at 118 exceeds .046, cosh^2(sigma) < 1.003, y >= 126*.046
    y = 126*Q(".046")
    assert 118*(exp_pair(Q(".046"))[1]-1/exp_pair(Q(".046"))[1])**2 < 1
    assert 1+Q(1,472) < Q("1.003")
    r = exp_pair(2*y)[0]
    assert (r+1)/(r-1) < Q("1.001")
    assert Q("1.003")*Q("1.001")*4*y**2*r < Q(".028")*Q(".046")*(r-1)**2
    assert odd(125,Q(118)) > Q(".987")
    # At x >= 185 and O <= .94, split at y=4
    assert Q(1,740) < Q(".037")**2
    assert 1-Q(".037")**2/3-Q(".037")/126 > Q(".99")
    assert (Q(126,127)-Q(".94"))*Q(".99")*4 > Q(".20")
    assert Q(126,127)*126*4*Q(".99")*4 > Q(".20")*exp_pair(Q(8))[1]
    # d_j=0 implies x>185 when j>P>=250
    assert 185*(exp_pair(Q(".036"))[1]-1/exp_pair(Q(".036"))[1])**2 < 1
    assert Q(".036")*252 > 9
    assert 10*9**2 < Q(".036")*exp_pair(Q(18))[0]
    print("PASS reference slopes < .028 and > .20, W/P^2 > 185")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    references()
    witness()
