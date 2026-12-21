"""Interval endpoints for the single t >= 64 proof (09-short.md)."""
from fractions import Fraction as Q
from two_structure_integral import exp_bounds

P = 55
T = 64
R = 26*T**3
H = Q(T, P)


def lo(z):
    return exp_bounds(Q(z)/4)[0]**4


def hi(z):
    return exp_bounds(Q(z)/4)[1]**4


def small_rows():
    # M <= 2 G0 + 0.000014 exp(-H), n/r <= (2 + 0.000014 exp(-H))/(1-X)
    assert 201*R**2*T**3 < Q(".000014")*lo(T-3*H)
    assert 2*Q(1,20)+Q(3,T)+Q(3,P) < 1
    assert Q(1,P)+Q(1,T) < Q(".034")
    assert 2-Q(3,34)-2*Q(".034")*Q("2.000014") > Q("1.7")
    assert (1+2/(Q("1.7")*34))**2 < Q("1.10")
    assert Q("2.000014")*Q(".926") < 2-Q(5,34)
    assert Q("2.000014")*Q(".9974") < 2-Q(5,1000)
    assert Q("2.000014")*Q(".999964") < 2-Q(5,100000)
    for h, a, power in ((2*H, Q(".926"), Q(".74")),
                        (Q(5), Q(".926"), Q(".46")),
                        (Q(5), Q(".9974"), Q(".84"))):
        assert 1-a+a/lo(h) < 1/hi(h*power*P/(P-2))
    assert Q(53,55)*(1-Q("1.81")/5) > Q(".60")
    assert lo(Q("1.81")) > Q("6.1")
    for t, power, top in ((64, Q(".74"), 1000), (128, Q(".46"), 1000),
                          (128, Q(".84"), R*hi(Q(64,20))),
                          (180, Q(".60"), R*hi(Q(116,20)))):
        assert 110*t*t*top**4 < Q(".002")*lo(t*power)
    assert (hi(2*H)-1) < 4*2*H
    assert 110*hi(Q(".000036")*128*4) < 115
    assert 110*hi(Q(".0026")*128*4) < 500
    assert 500*100000 < 115*R
    # A at t=64. In expressions for r <= R(t) use A <= (r/R(t))^2 Amax.
    amax = 115*R**3*P**2*(hi(H)-1)**2/lo(T)
    assert amax < Q(".086")
    assert 3*Q(1,20)+Q(4,64)+Q(4,P) < 1
    assert 40*hi(2*H)*amax*(1+amax)*hi(Q(".086"))*T*T < Q(".01")*Q("1.99")**2*R
    assert Q("1.08")*amax*hi(Q(".086")) < Q(".103")
    assert 1-Q(".034")*Q("2.000014") > 1/Q("1.08")
    assert hi(1)*Q(6)**2 < 100
    assert 128*hi(2*H)*Q(".0026") < 4
    assert Q(".45")*lo(2*H) > 4
    assert 400*R**2 < Q(".0001")*lo(Q(".74")*64)
    assert 110*64**2*1000**4 < Q(".002")*lo(Q(".74")*64)
    assert Q(8*34-2,34) > Q("1.8")*(2+Q(3,34))**2
    assert (34+Q(".01"))**2 < (1+Q(".25")/34)*(34-Q(".104"))**2
    print("PASS binomial rows, all p >= 55, r >= 34, t >= 64, r <= 26*64^3 exp((t-64)/20)")


def arcs():
    omega = H**2*lo(H)/(hi(H)-1)**2
    r0 = R*omega/T**2
    assert r0 > 1487 and Q(".026")**2*r0 > 1
    assert Q(1,20)-Q(1,P)-Q(2,T) > Q(".0001")
    # d log omega/dt >= -1/p. For a stronger growth bound, split at 100.
    assert Q(2,T)+Q(".006") < Q(".04")
    assert Q(1,20)-Q(1,P)-Q(2,100) > Q(".01")
    assert Q(100,6*P**2) < Q(".006")
    assert lo(16) > R and lo(15) < R
    assert 1487*Q(".121") > 9*16+30
    assert Q(".121")*1487*Q(".01") > Q(9,20)
    assert R > T**3 and Q(3,T) < Q(1,20)
    assert (1-Q(1,110)**2/6)**2 > Q(".999")
    assert Q(".999")*(1-Q(7,R))*(1-Q(1,8*T**2))/8 > Q(".121")
    assert 4*(2*T+Q(5,2)*hi(H))*Q(5,2)*hi(H) < R-5
    assert Q(1,20) > Q(1,T)+Q(1,P) and Q(1,20) > Q(2,P)
    assert Q(1,20) > Q(2,T)
    assert 4*Q(100)*Q(2)*Q(2)*Q(2)*Q(3)*R**5 < R**7
    assert 1 > 10**10/lo(30)
    print("PASS common exterior arc, r omega/t^2 > 1487, h < .026")


def amplitudes():
    assert P*(1-1/lo(H))*Q(".027") > 1
    assert Q(".5")-Q(".027") > Q(".47")
    assert 2*T**3 < Q("1e-19")*lo(T-H)
    assert (1-Q(1,32)) > Q(".968")*(1+Q(1,128)**2)
    assert Q(".968")*Q("1.02")**2 > 1
    assert Q(".968")**3*Q("1.055")**2 > 1
    assert Q("1.02")**2*Q(".968") > 1
    assert Q("1.001")*Q("1.055")/2 < Q(".53")
    assert Q(1,128) < Q(".001")*Q(".47")*T
    assert 2*Q(".027")*Q("2.02")+Q("1e-17") < Q("1.4")
    assert (3*Q("1.001")*Q("1.055")*Q("1.001")/(Q(".47")*T*T)
            +Q("1.001")**3*Q("1.055")*Q("2.1")/2) < Q("1.4")
    assert Q("1.001")**2*Q("1.055") < Q("1.11")
    assert Q(".53") < Q("1.11")*Q(".47")**2*T
    assert Q(".53")+2*Q(".027") < Q(".60")
    assert (Q(4,64)+Q(".53")*Q("1.385")/4) < Q(".4")
    assert Q("1.28")*Q(".53") < Q(".68")
    assert Q(".56")*Q("2.28")+Q(".085")*Q("1.28")**4*Q(".53")**2/2 < Q("1.4")
    assert Q(".56")+Q(".17")*Q("1.28")**3*Q(".53")**2/2 < Q(".65")
    assert Q("1.02")*(hi(Q(".34"))+1/lo(Q(".34")))/2 < Q("1.1")
    print("PASS T, Q, normalized amplitude and phase derivatives")


def gaussian():
    h = Q(".026")
    mu, nu = [Q(1), Q(".8")], [Q("1.15"), Q("1.06")]
    for i in range(2, 10):
        mu.append((i-1)*mu[i-2])
        nu.append((i-1)*nu[i-2]*Q(25,19))
    error = [h*(Q(".60")*nu[i+1]+nu[i+3]/4) for i in range(7)]
    x = [mu[i]+error[i] for i in range(7)]
    y = [Q("1.11")*x[i+2]+Q(".4")*h*nu[i+1] for i in range(4)]

    def triple(z, i):
        return z[i], z[i+2]+Q("1.4")*h*z[i+3], z[i+1]+Q(".65")*h*z[i+2]

    def check(row, bounds):
        assert all(value+Q(".0001") < Q(cap) for value, cap in zip(row, bounds))

    vals = triple(x,0)
    check((vals[0]-1, vals[1]-1, vals[2]-mu[1]), (".035",".211",".082"))
    d = triple(y,0)
    check((d[0], d[1]+Q("2.04")*triple(x,1)[2], d[2]+Q("1.1")*x[1]), ("1.28","7.23","3.21"))
    check(triple(x,1), (".87","2.10","1.18"))
    check(triple(x,2), ("1.14","4.33","2.02"))
    j = Q(".962")
    a = Q("1.214")/j
    b = Q(".085")/j
    assert Q("2.10")*h/P < Q(".003")
    assert Q(".789")/Q("1.035")-(Q(".53")*h*a)**2/4 > Q(".75")
    assert Q("7.23")+a*Q("1.28")+2*b*(Q("3.21")+b*Q("1.28")) < 10*j
    da = (Q("2.10")+a*Q(".87"))/j
    db = (Q("1.18")+b*Q(".87"))/j
    dda = (Q("4.33")+a*Q("1.14")+2*da*Q(".87"))/j
    ddb = (Q("2.02")+b*Q("1.14")+2*db*Q(".87"))/j
    assert dda+2*b*ddb+2*db**2+(Q(".53")*h*da)**2/2 < 17
    assert 10*Q(".027")+Q(17,2*P) < Q(".62")*Q(".94")*Q(".75")
    assert Q(".62")*Q(".3") < Q(".19")
    print("PASS Gaussian integrals, Z0 > .75, slope > -.62 G")


def density():
    assert 4*10**14*T**4 < Q(".001")*lo(T-2*H)
    t = Q("33.09")
    low, high = lo(t), hi(t)
    eta_lo = t*t*low/(high-1)**2
    eta_hi = t*t*high/(low-1)**2
    assert Q(5500,5501)**2 > Q(".9996")
    assert t/5500 < Q(".0061")
    g2 = Q(".9969")**2
    assert Q(".9175")**2*(g2+4*10**10*eta_hi) < g2
    assert Q(".9181")**2*(1+4*Q(".9996")*10**10*eta_lo) > 1
    assert t/2-Q("1.0031") > Q("15.54") and t/2-1+t/(low-1) < Q("15.55")
    upper = 2*Q("1.0031")+Q("15.55")*(1-Q(".9175"))
    lower = Q(".9999")*(1+Q(".9175"))+Q("15.54")**2*Q(".9175")*(1-Q(".9181")**2)
    assert upper**2 < Q(".30")*lower
    print("PASS no low value for lambda <= 1e14 and density witness above 1e14")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    small_rows()
    arcs()
    amplitudes()
    gaussian()
    density()
