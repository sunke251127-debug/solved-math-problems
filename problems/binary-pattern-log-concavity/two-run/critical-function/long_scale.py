"""Exact budget for 09-long.md, including the small re regime."""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
from two_derivative import exp_bounds

HMAX = Q(".077")
R = Q("9.38")
N = 88
STEP = 200
BASE = 10**15


@lru_cache(None)
def bounds(x):
    a, b = exp_bounds(x)
    return Q(a*BASE//1, BASE), Q(b*BASE//1 + 1, BASE)


def lo(x):
    return bounds(x)[0]


def hi(x):
    return bounds(x)[1]


def fourier():
    h = HMAX
    assert R*R < N and (1-Q(1,8)**2/6)**2*(1-h*h/12) > Q(".99")
    # Geometric/continuous tails beyond |H w|=.25.
    assert 4*Q(".63")**2 < Q(16,1)*Q(7,22)**2*(1-h*h/12)
    assert 20*N**4*(4*h/Q(".63"))**(N-5) < Q("1e-12")
    assert (1+Q(1,N))**4*(4*h/Q(".63")) < 1
    # Hyperbolic log on the disk |w| <= .27.
    u = Q(".27")
    assert h*h+Q(1,16) < u*u
    assert (hi(u/2)+1/lo(u/2))/24 < Q(".085")
    assert 1-Q(".085")*u*u/2 > Q(".996")
    dx = Q(".085")*u/Q(".996")
    assert Q(".085")/Q(".996")+dx*dx < Q(".1")
    assert Q(".043")/Q(".996")+3*dx*Q(".085")/Q(".996")+2*dx**3 < Q(".1")
    assert 1+h/2+h*h/12 < Q("1.04")
    assert Q(1,2)+h/12 < Q(".51")
    m = tuple(map(Q, ("1.02","1.05","1.07","1.92","3.43","8.05","18.8")))
    sq = hi(Q(1,6*N))*N/((N-2)*Q(".99"))
    assert sq < m[0]**2
    for i in (2,4,6):
        mul = Q((i-1)*N,N-1-i)/Q(".99")
        assert sq*mul**2 < m[i]**2 and sq*sq*mul < m[i-1]**4
        sq *= mul**2
    # A normalized moment at order i is the previous one times mul.
    print("PASS Fourier and disk estimates")
    return m


def costs(m):
    c = Q("1.024")
    pad = Q("1e-9")
    assert c > 1+Q(2,N)
    for i, cap in ((2,Q(".26")),(3,Q(".50"))):
        assert c*(m[i+1]/R+c*Q(".05")*HMAX*m[i+2])+pad < cap
    gradient = (m[2]/2 + c*Q(".05")*HMAX**2*m[4]
                + c*Q(".05")*HMAX*(Q("1.04")*m[4]+Q(".34")*m[6]))
    assert gradient+pad < Q(".63")

    def mix(i):
        return m[i+1]/(2*R)+c*Q(".05")*HMAX*m[i+2]
    diff = mix(2)+mix(1)/R+Q("1.012")*Q(".52")*(m[2]+m[3]/R)
    both = mix(2)+mix(0)+Q(".52")*(Q("2.04")*(m[2]+m[3]/R)+m[1]/R+m[2]/N)
    assert diff+pad < Q(".84") and both+pad < Q("1.70")
    assert Q("1.04")*m[2]+m[1]/R+pad < Q("1.4")
    # Gamma comparison on three columns for s >= 88.
    for n, second, third in [(N, Q("1.05"), Q("1.83")), (N-1,Q("1.05"), Q("1.87"))]:
        val = Q(n,n-1)*hi(Q(1,6*n)+Q(N-n,N-1))*Q(N,n-2)**2
        assert val < second**2 and val*Q(3*N,n-4) < third**2
        if n == N:
            assert val*Q(3*N,n-4)**2 < Q("3.24")**2
    print("PASS scaled derivative and simultaneous difference costs")


def parameters():
    l, t = Q(".35"), Q("4.21")
    h = t/55
    assert h < HMAX and t/4 > (1+Q(1,N))*(1+h/2+h*h/12)
    assert l*(Q(5,2)+Q(4,N)+l/12) < 1-Q(1,N)
    assert l/(12+t*t) > Q(1,110)+t/(12*55**2)
    assert l/24*(1-h/2) > Q(1,110)
    assert Q(1,2)-1/t+1/(lo(t)-1) < Q(".29")
    assert (hi(t)+1/lo(t)-2) < 200*t*t*Q(".14")**2
    assert (lo(Q(4))-1)/(lo(Q(4))+1) > Q(".96")
    assert (lo(Q(6))-1)/(lo(Q(6))+1) > Q(".995")
    assert (lo(Q(6))+1)/(lo(Q(6))-1) < Q("1.005")
    for b, upper in ((Q(2), Q("2.11")), (Q(3), Q("3.06"))):
        z = b*(1+Q(1,N))
        assert z*(1+2/(lo(2*z)-1)) < upper
    assert 4*Q(3)/lo(Q(6)) < Q(".032")*(Q(".995")-Q(".14")/N)
    assert 100*(1-Q(".14")**2)-1 > 97
    assert 3*Q("1.005") < 97*Q(".032")
    assert 9*Q("1.005")**2 < 97*Q(".096")
    assert Q(N**2,N**2-1) < Q("1.001")
    assert 3*Q(".79")+2*Q(".29")*(1+2*Q("1.001")) < Q("4.2")
    assert Q(".99")**2 < 1-Q(".14")**2
    print("PASS tilt and mean bounds")


def margin(p, k, box, e, region, fraction):
    left, t, B, C = box
    rt = R
    h = t/p
    X = C+2*B*B*t
    if region == 4:
        cap = C+Q("1.032")*B*B*t
        v = cap*t*Q("1.005")*e*(1+Q(2,k))
        u = Q(".096")
        rad = Q(1,2)+B*Q(".032")
    else:
        cap = X
        vmax = Q("2.11") if region == 2 else Q("3.06")
        v = (C+Q("1.2")*B*B*t)*t*vmax/k
        u = Q("1.001")
        rad = Q(1,2)+B*fraction
    d = 1-Q("2.4")*B*e
    assert 1-Q("1.62")*v > 0
    lower = (d+d*d*left/4)*(1-Q("1.62")*v)
    replace = Q("1.05")*C+(1-fraction)*(Q("1.05")*X+2*B*C*t*Q("1.87")/rt)
    trim = (Q("1.83")*B*cap*t*u/rt+Q("1.05")*(v/left+rad*rad*t/k)
            +(2*rad**3*t*t/3+2*rad**2*t)/k
            +Q("1.62")*(rad**4*t**3/6+2*rad**3*t*t/3)/k)
    kernel = (Q(".26")*t*(C+X)+B*C*t*t/rt+Q("1.70")+Q(".26")*(rad*t)**2
              +2*B*t*(Q(".63")+Q(".25")*cap*t*u/rt)+Q(".84")*t)
    a = Q("1.05")+Q(".26")*h
    step = a*(C/2+X)+2*B*C*t*(Q("1.87")+h/2)/rt
    radius = Q(1,2)+B
    q = 2*(hi(h)-1)*(e+Q(1,k))/(Q(".99")*(1-1/lo(left)))
    mark = (6*step+4*radius*Q(".63")*h+Q("4.2")*(Q("1.83")+h/2)*cap*t/(2*rt)
            +2*radius*Q("1.4")+4*a*radius**2*t)
    return lower-replace-trim-kernel/p-q*mark


def check(p, k, region, lam=50):
    smallest = 1
    count = 0
    for a in range(35*STEP//100,421*STEP//100):
        left, t = Q(a,STEP),Q(a+1,STEP)
        h = t/p
        B = Q(1,2)-1/t+1/(lo(t)-1)
        C = (1-t*t*hi(t)/(hi(t)-1)**2)/left
        assert B < Q(".29")
        # Respect t/4 + B_actual*mu_r/r <= (1+1/k)G0.
        e = Q(region,k) if region < 4 else Q(".14")
        if region >= 3:
            b = left/2-1+left/(hi(left)-1)-h/2-h*h/12
            rhs = (1+Q(1,k))*(1+h/2+h*h/12)-left/4
            if rhs < 0:
                continue
            assert b > 0
            e = min(e,rhs/(b*(Q(".96") if region==3 else Q(".995"))))
        phi2 = (hi(t)+1/lo(t)-2)/t**2
        upper = Q(isqrt(int(10**20*phi2/(phi2+4*lam)))+1,10**10)
        e = min(e,upper)
        assert e <= Q(".14")
        for s in ((0,1) if region<4 else (0,)):
            bound = margin(p,k,(left,t,B,C),e,region,s)
            if bound < smallest:
                smallest = bound
                where = (a,s)
            count += 1
    print("min margin in 1e-6", p,k,region, count, int(10**6*smallest),where)
    assert smallest > Q(".001")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    costs(fourier())
    parameters()
    check(55,88,2)
    check(55,88,3)
    roots = {}
    for row in Path(__file__).with_name("window_contacts.txt").read_text(encoding="utf8").splitlines():
        minimum, _, _, _, bound = map(int, row.split())
        roots[minimum] = bound
    for first, end, lam in ((55,70,250),(70,100,160),(100,150,110),(150,250,90),(250,2623,50)):
        assert all(roots[max(p,56)] > 100000*lam*p*p for p in range(first,end))
        check(first,88,4,lam)
    print("PASS all lambda thresholds, p=55..2622 from the window records")
