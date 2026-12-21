"""13-high-small.md 的有理端点和高斯矩比较。"""

from fractions import Fraction as Q

from compact_bound import K, PI, lower, upper, lo_sqrt, hi_sqrt


def cosh(t):
    return (upper(t) + upper(-t)) / 2


def density():
    # z <= 10^32 implies y >= 49.
    a = Q(1, 2*10**16)
    assert a-a**3/6 > Q('4.9e-17')
    assert 1/(1-upper(-49))**2 < Q('1.25')
    assert 5*K < Q('.001')*lower(48)**2
    assert Q(54, 2*10**16) < Q('1e-13')
    # p' = 1500. Evaluate exp(-71.3) by squaring.
    t = Q('71.3')
    xl, xh = lower(-t/1500), upper(-t/1500)
    rl, rh = lower(-t/2)**2, upper(-t/2)**2
    assert xl/(1-xl) > Q('20.54') and xh/(1-xh) < Q('20.55')
    sl, sh = (1-rh)/(1-xl), (1-rl)/(1-xh)
    amin = 10**32*rl/(xh*sh)**2
    amax = 10**32*rh/(xl*sl)**2
    assert (1+4*amax)*Q('.9522')**2 < 1
    assert (1+4*amin)*Q('.9524')**2 > 1
    mu = 2 + Q('20.55') + 749*Q('.0478') + Q('.9524')*Q('20.55')
    V = Q('20.54')*Q('21.54') + (749-Q('20.55'))**2*Q('.9522')*(1-Q('.9524')**2)
    assert mu**2 < Q('.129') * V
    print("density witness: p'=1500, t=71.3, H < .129 from z=10^32")


def reference():
    assert K/cosh(1)**2 > 56
    assert K*Q('.999')*20/cosh(20)**2 > Q('55.001')
    assert K*Q('.999')*Q('21.4')/cosh(Q('21.4'))**2 > Q('18.001')
    assert 4*cosh(Q('1e-13'))**2/(lower(20)-upper(-20))**2 < Q('1e-15')
    assert 1-Q('.13')*(K+1)/K > Q('.869')
    assert Q('.999')*Q('.869')/(1+Q('1e-15')) > Q('.867')
    assert Q('.867')*Q('21.4') > Q('18.001')
    assert (1+Q('1e-15'))/Q('.999') < Q('1.002')
    assert Q('1.002')*Q('55.001')/20 < 3
    assert Q('55.001')/Q('.867') < 64
    assert Q('19.001')/Q('.867') < Q('1.22')*18
    assert Q(54, 40)**2 < 2 and 2*(K+2)**2 < 3*K*K
    print("reference: P >= 18, 20 < y < min(64,1.22P), mE < 3")


def small_arc():
    # K^(1/8)>177, K^(3/4)>3e13, K^(7/8)>5e15.
    assert 177**8 < K and (3*10**13)**4 < K**3 and (5*10**15)**8 < K**7
    assert 18 < 4*177
    assert Q(12, 4**16) < Q(2, 3)
    assert 12*K*K * Q(10**10, K)**16 < Q('1e-80')
    assert Q(4*10**10, 5*10**15) < Q('.00001')
    assert Q(8*10**10, 3*10**13) < Q('.01')
    assert Q(2400*K, K-1) < 2401 and Q(2*2400**2*K, K-1) < Q('1.16e7')
    assert (1+Q(12*2401, 5*10**15))*upper(Q('1.16e7')/(3*10**13))-1 < Q('.00024')
    print("support and small radii: D_* = 4 k^(1/8), G > 1")


def gaussian():
    r = Q('.004')
    c, m, B = 3, 30, Q('6.5')
    a, b, b2 = 4/r, c/(4*r), c/(6*r*r)
    eta = 1+B*c*m*r/4
    assert eta == Q('1.585') and eta*m*r/2 < Q('.1')
    c0 = eta**4/10+(B*c)**2/4
    d1 = B*c*m+c0*m*m*r/2
    d2 = 2*B*b*m+c0*m*m
    local = hi_sqrt(2) * (14*a/r + 132*(b2+a*b) + 900*b*b
                          + 12*d2 + d1*(12*a+120*b)) + 16/r**2
    assert local < 132000000
    ratio = 4*(r/2/PI)**2
    assert ratio/(2*(1+ratio)) > Q('8e-7')
    assert 2 + 676*8 < lower(11)
    assert 2*3*163*5 < 10000
    assert 10**4 * 10**25 < lower(60)**2
    assert Q('8e-7')*10**10 > 678 + 120
    assert 2*Q('.86')/(1+Q('1.14')**2) > Q('.7')
    assert 100 * Q('.7')*(K-1) > 69*K
    assert Q(2, 13)*Q('.985')/Q('1.015')*(1-Q(900, 4*10**10)) > Q('.14')
    print("Gaussian: local moments plus Gaussian tails times M <", local//1 + 1)


def negative():
    assert lower(20) > 400*150
    assert 15000**2 < K*K*(1-12*Q('.1')**16*15000**2)
    assert 40/lo_sqrt(Q(1, 10)*K) < Q('1.3e-7')
    w, r = Q('1.3e-7'), Q('.004')
    assert 2*Q('1.16')*(w/r)**2 < Q('2.5e-9')
    assert Q('1.16')**3*Q(15000, K)**2 < Q('.5e-9')
    assert 2*15000*Q('3e-9')+Q(2*15000, K) < Q('.0001')
    assert 2*Q('1.15')*w/r < Q('.000075')
    assert Q('1.000075')/Q('.999925') < Q('1.00016')
    loss = Q('.0001') + Q('1.585')*30*w + 40**2*(w/r)**2/2
    assert Q('1.00016')*(1+1000*w)*upper(loss) < Q('1.001')
    assert (1-Q(1, 36))*(1-Q(1, 18**2))/24 > Q(1, 25)
    assert Q(1, 25) > Q(1, 36)
    assert Q(15000, K)**2 < Q('1e-20')
    assert 2*20*(1-Q('1e-20'))*(1-Q(2, 18**2))*(1-Q(2, K)) > 1
    assert 4*Q(64, K)+2*Q('1e-20')*64 < Q('1e-6')
    assert upper(Q('1e-6')) < Q('1.00001')
    h = 4*Q('1.22')/18
    assert h < Q('.272') and upper(Q('.272'))-1 < Q('1.16')*Q('.272')
    assert Q('1.001')*Q('1.00001') < Q('1.002')
    assert Q(140000000, K//10)+Q(3, K) < Q('1e-8')
    assert Q(140000000, K//10)+Q(4*13, 2*K) < Q('1e-8')
    error = 9000*Q('1e-8')+Q('1.002')*3*upper(h)
    assert (9000+error)/(1-Q('1e-8')) < 10000
    # Denominator, k+1 and Delta^2 in (8).
    assert 9000*Q('1e-8')+10000*Q('1e-8')+Q(10000, K)+Q(2*5000**2, K) < Q('.001')
    for p in range(18, 55):
        ee = Q('1.002')*(p+Q('1.001'))*(Q('.003')/20 + Q('1.003')*Q('1.16')*4/p**2)
        assert ee < Q('.28')
    assert 1+18/(2*(3*18+Q('.001'))) - Q(26*15000, K) > Q('1.166')
    assert Q(677*15000, K) < Q('.000001')
    assert Q('1.166')**2 / Q('1.000001') > Q('1.35')
    print("two roots: negative term <= 1.001 exp(-2ke) + k^-2, excess < .28")


def long_rows():
    v, t = Q(1, 18), Q(1, 3)
    assert (1-v*v)*(1-Q(1, K))/24 > Q('.0415')
    assert (1+Q(1, K))*(1+v)/2+v < Q('.584')
    assert 2*Q('.0415')/(1+Q('.0415')*t*t) - v*Q('.584')/(1-Q('.584')*t) > Q('.0423')
    assert upper(v*t)*(1+Q(1, K)) < Q('1.019')
    assert Q('1.001')*Q('1.019')*Q('1.22') < Q('1.25')
    h = Q('1.25')/3
    assert upper(h)-1 <= h+Q('.58')*h*h
    assert Q('.0423') - Q('.58')*Q('1.25')*v > Q('.002')
    assert 1-(1+v+Q(5, K))*t > Q('.64')
    assert t/Q('.64') < Q('.54')
    assert cosh(Q('.54'))/6+v*v*upper(Q('.54')) < Q(2, 9)
    assert (1+Q(2, K))/(8*Q('.64')**2) < Q('.31')
    assert upper(4*t)-1+Q('.31')*t*t <= 9*t
    assert 9*upper(2*t)+2*v < 20
    assert 20*Q('1e-12')+Q('.31')*t+1/(8*Q('.64')) < Q('.30')
    assert 1/(Q('.58')*10**16) < Q('1e-12')
    assert Q('.5')-Q('.54')/4 >= Q('.365')
    assert Q('.365')*(1-Q(3, K)) > Q('.36')
    assert 1/(1-Q('.36')*t) < Q('1.14')
    assert Q('.8')/Q('1.25') > 2*Q('1.14')*Q('.25')
    assert Q('1.14')*Q('1e-12') < Q('.01')*Q('.25')
    print("long rows: Delta_* <= vt - .0423 t^2, log(R/R0) <= -.05 t^2/s")


if __name__ == '__main__':
    assert __debug__
    density()
    reference()
    small_arc()
    gaussian()
    negative()
    long_rows()
