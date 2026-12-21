"""有限格距中段。复用连续页的有理指数、根号及双曲函数包围。"""
from fractions import Fraction as Q
from math import factorial
from two_derivative_middle import (
    down, up, lo_sqrt, hi_sqrt, exp_box, cos_lower, hyper,
)


P0 = 10000
K0 = 124
GU = Q("1.0013")
GL = Q(".9987")
WL = Q(".999999")
E0 = Q(".31")
HMAX = Q(".0024")


def pair():
    p = Q(P0)
    k = Q(K0)
    ell = p-2
    assert 6*6*(1+2/(k-1)) < 55
    assert 54*(1+2/(k-1)) < 55
    assert 3*p/ell < Q("3.01") and 2*p/ell < Q("2.01")
    assert exp_box(Q("3.01"))[1] < 22 and 2*exp_box(Q("2.01"))[1] < 22
    assert 4*(k+1)/(k+5) > Q("3.86")
    sharpen = (1-1/p)*(1+(1-2/p)*Q("3.86")**2/24)
    assert 4/sharpen**2 < Q("1.56")
    assert (ell/(5*p))**4/24 > Q(1, 16000)
    assert 4*ell/5-2 >= Q(".79")*p
    assert (Q(".79")*p-25)/(3*p) > Q(".26")
    assert (Q(".26")*(k-1))**25/factorial(25) > 10**10*k
    assert Q(72*16000, 10**10) < Q(".001")
    assert (Q(".49")*5-1)*ell-Q("5.04") > Q("1.02")*(ell-2)
    assert 2*k-1 < Q("2.02")*(k-1)
    assert (2*(k+2)/k)**2 < Q("4.14")
    denom = (1-1/p)*(1-2/p)*(1-3/p)*(1+(1-2/ell)*(k-1)/(5*(k/4+1)))
    assert denom > Q("1.74")
    assert Q("4.14")*(1+Q(".751")*24/Q("1.74")) < 48
    assert (k+2)**2/(400*k**2) < Q(".003")
    assert 4*Q(".997")**2*k**2/((k+1)*(k+3)) > Q("3.8")
    assert Q(128, 100)+Q("1.6") < Q("3.8")
    print("pair OK: 128 + 1.6 lambda/k^2 for 0<u<=.75r")


def setup():
    # 0<H<=24/p 时 G<=1+H/2+H^2/12，omega>=1-H^2/12。
    assert HMAX == Q(24, P0)
    assert 1+HMAX/2+HMAX**2/12 < GU
    assert 1-HMAX/2 > GL
    assert 1-HMAX**2/12 > WL
    _, fu, _, bu = hyper(Q("1.8"))
    assert bu*fu/lo_sqrt(800) < Q(".1") and bu < Q(".92")
    _, fu, bl, _ = hyper(Q("4.3"))
    assert fu*fu/(fu*fu+800) < E0**2
    assert (bl-(GU-1))*E0 > GU
    assert Q(1, 1)/lo_sqrt(1-2*E0**2) < Q("1.113")
    assert hi_sqrt((1+E0)/(1-E0)) < Q("1.38")
    assert 2*Q(126, 124)/(GL*lo_sqrt(1-E0**2)) < Q("2.15")
    assert Q(".89")*2/Q(22, 7)**2*Q(123, 124) > Q(".17")
    assert 1-E0**2/(1-E0**2) > Q(".89")
    z = (Q(22, 7)/Q("1.8"))**2
    assert exp_box(Q(".4")*z)[1] < 1+Q(".999")*z
    assert (1-(Q(22, 7)/P0)**2/6)**2 > Q(".999")
    assert WL*(1-Q(".05")**2/6)**2 > Q(".999")**2
    assert (Q(2, 1)/Q(22, 7))**2*WL > Q(1, 4)
    assert Q(2, 1)/Q(22, 7) > Q(".63")
    # rho <=.0016, H<=1 时。
    assert 4*4*(E0/lo_sqrt(1-E0**2))/(GL*(1-exp_box(Q("-3.6"))[1])) < 16
    assert 4*exp_box(1)[1]/(Q(".749")*lo_sqrt(1-E0**2)*(1-exp_box(-8)[1])) < 16
    v = Q(".0016")*Q("1.38")
    assert (1-v)/(1+Q(".0016")) > Q(".996")
    assert v/(1-v) < Q(".003")
    assert (1+v)*Q("1.113") < Q("1.12")
    # H>1 时 e<.0005。
    assert Q(4, P0-4) < Q(".0005")
    assert (1+Q(".0005"))/(1-Q(".0005"))*Q("1.113") < Q("1.12")
    print("normalization, support and prefix bounds OK")


def few_singles():
    assert Q(1, 1)/lo_sqrt(1-Q(1, 62)**2) < Q("1.001")
    assert Q("1.001")*Q(126, 124)/GL < Q("1.02")
    assert Q("1.001")*Q(125, 124)*2 < Q("2.02")
    assert hyper(Q("6.3"))[0]*exp_box(Q("-.00126"))[0] > Q("40.04")
    assert 1+Q("2.02")**2 < Q("2.26")**2
    assert Q("12.6")/(P0*GL*(1-exp_box(Q("-3.6"))[1])) < Q(".0014")
    assert Q("1.005")*Q("1.001")*Q("1.0014")/lo_sqrt(Q(".99")) < Q("1.014")
    assert Q(".00126")/WL < Q(".0013")
    assert Q(".0013")+1/GL < Q("1.003")
    assert Q(123, 124)/(GU+Q(2, 124))**2 > Q(".95")
    assert exp_box(Q("1.003")**2/(Q("1.9")*124))[1] < Q("1.005")
    assert Q(1, 2)/(GL**2*(1-hi_sqrt(Q(2, 124))/GL)) < Q(".60")
    assert 1+Q(".0013")*hi_sqrt(Q(2, 124))-2*Q(".60") < 0
    ex = exp_box(4)[0]
    coth2 = (ex+1)/(ex-1)
    ends = tuple(map(Q, ("1.8", "2.4", 3, 4, 5, "6.3")))
    for a, c in zip(ends, ends[1:]):
        b = hyper(c)[3]
        phi = hyper(a)[0]
        mu = GU+Q("1.02")*b
        low = 1-(Q(".60")*(Q("2.26")*(1+2*b*b)+mu**2)+Q(".0013")*mu)/124
        ex = exp_box(Q("4.08")/phi)[1]
        up0 = Q("1.014")*coth2*(ex-1)/(ex+1)
        assert low-up0 > Q(".015")
        print("finite y<=2", a, c, "margin floor *10^6", (low-up0)*10**6//1)

def compact():
    assert 2*GU < Q("2.003")
    assert 6*GU*GU < Q("6.016")
    caps = tuple(map(Q, (".20", ".055", ".0023", ".0055", ".060", ".58",
                         ".010", "1.60", ".25", ".64", ".50", "6.2")))
    maxima = [Q(0)]*len(caps)
    count = 0
    for j in range(45, 300):
        al, au = Q(j, 25), Q(j+1, 25)
        fl, _, bl, _ = hyper(al)
        _, fu, _, bu = hyper(au)
        bl -= GU-1
        cl, cu = down(WL-1/fl**2), up(1-1/fu**2)
        L = up(bu**2+cu)
        assert bl > 0 and 0 < cl <= cu
        cap_e = min(E0, up(GU/bl), hi_sqrt(fu*fu/(fu*fu+800)))
        for i in range(78):
            el, e = Q(i, 250), min(Q(i+1, 250), cap_e)
            if el > e:
                continue
            count += 1
            d = hi_sqrt(e*e/(1-e*e))
            B = hi_sqrt(e*e/(1-2*e*e))
            h2 = min(Q(1, 124), up(20*d/(GL*fl)))
            h = hi_sqrt(h2)
            vl = down(WL+el*(cl+bl**2*(1-e**2)))
            vu = up(1+e*(cu+bu**2*(1-el**2)))
            ml, mu = down(1+al-min(bu*e, GU)), up(GU+au-bl*el)
            assert WL <= vl <= vu and 1 < ml <= mu
            sv, sl = lo_sqrt(vl), hi_sqrt(L)
            Q1 = GU+au+B*sl
            P = 1+(B+B**3)*L
            C3 = Q("2.003")+B*au*L+(4*B**3+3*B**5)*L*sl
            C4 = Q("6.016")+B*au*au*L+4*B**3*au*L*sl+(9*B**3+27*B**5+15*B**7)*L**2
            phase = 2*GU+HMAX+(1+B)*B*sl+Q(".003")*(au+B*sl)
            vals = (phase*h/sv, C3*h/(6*vl*sv), C3*h2/(6*vl*ml),
                    C4*h2/(24*vl**2), P*h/(sv*ml), mu*h/sv,
                    (1+P)*h2/(2*vl), Q1/ml, vu/ml**2,
                    au*au*h2, L*h2, au*au*vu*h2)
            assert all(v < cap for v, cap in zip(vals, caps)), (j, i)
            maxima = [max(x, y) for x, y in zip(maxima, vals)]
    print("finite parameter boxes", count, "ceilings *10^6")
    print(*(-(-x*10**6//1) for x in maxima))


def unbounded():
    a = Q(12)
    eps = Q(2, P0)
    gm = 1/a+eps
    assert gm < Q(".084")
    assert 1-2*gm > Q(".91")**2
    assert (1-gm)**2*(1-Q(".092")**2) > Q(".82")
    assert gm/(1-gm) < Q(".092")
    assert 20/(Q(".91")*Q(".499")) < 46
    assert exp_box(18)[0] > 500
    assert Q(1, 1)/lo_sqrt(1-2*Q(".092")**2) < Q("1.02")
    B = Q("1.02")*Q(".092")
    assert Q("1.02")*(1+B**2) < Q("1.30")*Q(".82")
    assert Q("1.02")*(1+4*B**2+3*B**4) < Q("1.4")*Q(".82")
    assert Q("1.02")*(1+13*B**2+27*B**4+15*B**6) < Q("1.5")*Q(".82")
    assert Q("1.1")/a+1 < Q("1.2")
    assert 1+gm+B < Q("1.2")
    # H>1 情形在 a>=5000。指数只在 a=50 验证更弱的衰减。
    assert Q("1.1")*50*hi_sqrt(46)*exp_box(-Q(".4998")*50)[1] < Q(".0001")
    # H<=1 时前缀项相位系数不超过 .003(1+B)a。
    assert 2*gm+eps+(1+B)*B+Q(".003")*(1+B) < Q(".28")
    h2 = 46*exp_box(-Q(".9998")*a)[1]
    ratio = 46*exp_box(-Q(".9996")*a)[1]
    assert Q(".28")*a*hi_sqrt(ratio)+Q(".0001") < Q(".20")
    assert Q("1.4")*a*hi_sqrt(ratio)/6 < Q(".055")
    assert Q("1.4")*h2/6 < Q(".0023")
    assert Q("1.5")*a*a*ratio/24 < Q(".0055")
    assert Q("1.30")*hi_sqrt(Q("1.2")*ratio/a) < Q(".06")
    assert Q("1.2")*a*hi_sqrt(ratio) < Q(".58")
    assert Q("1.15")*h2 < Q(".010")
    assert Q("1.1")/a**2+gm < Q(".25")
    assert a*a*ratio < Q(".042")
    assert Q("1.2")*46*a**3*exp_box(-Q(".9992")*a)[1] < Q(".60")
    print("finite a>=12: all derivative and strip bounds OK")


def principal():
    # 独立核验 [0,7] 的有限格距振幅，直接放入 .996 的前缀下界。
    n = 256
    bad = good = zlo = zhi = Q(0)
    exp_hi = lambda x: -Q(".495")*x**2+Q(".0055")*x**4
    for j in range(7*n):
        a, x = Q(j, n), Q(j+1, n)
        g0 = down(Q(".996")*exp_box(-Q(".51")*x**2-Q(".0055")*x**4)[0])
        g1 = up(Q("1.12")*exp_box(max(exp_hi(a), exp_hi(x)))[1])
        w = Q(".20")*x+Q(".055")*x**3
        c = down(cos_lower(w))
        u = 1+Q(".0023")*x**2
        assert u < 2
        zlo += c*(g0 if c > 0 else g1)
        zhi += g1
        if c > 0:
            good += c*g0*a*a/2*(2-u)**2*max(0, 1-(Q(".58")*x*u)**2/12)
        else:
            good += c*g1*x*x/2*u*u
        bad += g1*(Q(".06")**2*x**4/8+Q(".03")*x**3*u*min(1, w))
    gap = (good-bad)/n
    zlo, zhi = zlo/n, zhi/n
    print("finite 0..7: scaled 10^6 lower, upper, lower",
          zlo*10**6//1, -(-zhi*10**6//1), gap*10**6//1)
    assert Q("3.14")*Q(".999")/Q(".8") > Q("3.9")
    assert 3*Q("3.14")*Q(".999")/(2*Q(".8")) > Q("5.85")
    assert (3*Q("3.14")*Q(".999")/2)**2 > Q("1.8")**2*Q("6.2")
    assert Q(".63")*Q("3.14")/hi_sqrt(Q(".042")) > Q("5.85")
    assert Q(".63")**2*Q("3.14")/hi_sqrt(Q(".60")) > Q("1.5")
    assert Q(".05")/HMAX > 20 and Q(".05")*lo_sqrt(124)/HMAX > 200
    assert Q(400)*124**2/(2*200)*(1+Q(200)**2/124)**-59/59 < Q(1, 10**100)
    a, b, c = Q(7), Q("3.9"), Q("5.85")
    s = Q(".17")
    u, v = 1+b*b/124, 1+c*c/124
    t0 = (1+a*a*s)*exp_box(-s*a*a)[1]/(2*a*s*s)
    t1 = 124**2/(2*b)*(u**-59/59-u**-60/60)
    t2 = 124**3/(2*Q("1.5")**3)*(v**-58/58-2*v**-59/59+v**-60/60)
    tail = t0+(t1+t2)/Q(".999")**3+Q(1, 10**100)
    assert tail < Q(".011")
    print("finite tails: ceiling *10^6", -(-tail*10**6//1))
    assert zlo-Q("1.12")*tail/49 > Q("1.12")
    assert zhi+Q("1.12")*tail/49 < Q("1.45")
    assert gap-Q("1.12")*tail*Q("1.6")**2/2 > Q(".26")
    print("finite principal: 1.12 < Z < 1.45 and gap > .26")


def secondary():
    gamma = Q("1.12")
    assert gamma/Q(".999") < Q("1.122")
    assert Q("1.122")*Q("1.28")*hi_sqrt(Q(2)) < exp_box(Q(".72"))[0]
    ends = tuple(map(Q, ("1.8", "2.5", 3, 4, 5, 6, 7, 8, 9, 10, 12)))
    cuts = tuple(map(Q, (".8", "1.25", "1.5", "1.8", "2", "2.1", "2.1",
                         "2.1", "2.1", "2.1")))
    assert len(ends) == len(cuts)+1
    assert 20/(Q(".499")*lo_sqrt(1-2*(Q(1, 9)+Q(2, P0)))) < 46

    def gamma_tail(w, v, f):
        return f*hi_sqrt(v)*124/(120*w)*(1+w*w/124)**(-60)

    for a, b, p in zip(ends, ends[1:], cuts):
        f = hyper(a)[0]
        co = cos_lower(p)
        c = 1 + min(co, gamma*co)
        assert c-Q("2.15")/f > Q(".36")
        L = (b-1)**2+1
        R = Q(124) if a < 6 else Q("4.6")*L
        v = Q("12.5")
        w = Q(".999")*p*lo_sqrt(R/L)
        assert w > 4
        tail = R*gamma_tail(w, v, Q("1.122"))
        assert tail < Q(".07")
        small = Q(0)
        if a >= 6:
            r0 = max(Q(124), exp_box(Q(".9998")*a)[0]/46 if a >= 9 else Q(124))
            W = Q(".999")*p*lo_sqrt(r0/L)
            U2 = 2*(R+2)*GU/(GL*f*lo_sqrt((a-GU)**2-GU**2))
            small = gamma_tail(W, v, Q("1.122"))*exp_box(U2)[1]
            assert small < Q(".07")
        print("finite secondary", a, b, "tail ceilings *10^6",
              -(-tail*10**6//1), -(-small*10**6//1))
    # a>=12，单调函数仅需在 12 核实。
    a = Q(12)
    f_low = Q(".499")*exp_box(Q(".9998")*a)[0]/a
    assert f_low*lo_sqrt(1-Q(".092")**2)/20 > 100
    assert Q("2.15")/f_low < Q(".001")
    assert 1+Q("1.12")*cos_lower(Q("2.1")) > Q(".43")
    assert gamma/Q(".63")*Q("1.28")*hi_sqrt(Q(6)) < exp_box(Q(".42")*100)[0]
    assert Q(".63")*Q("2.1") > Q("1.3")
    r0 = exp_box(Q(".9998")*a)[1]/46
    w = Q("1.3")*lo_sqrt(exp_box(Q(".9996")*a)[0]/46)/a
    v = Q("1.2")*a*exp_box(Q(".0004")*a)[1]
    assert w > 6
    assert r0*gamma_tail(w, v, gamma/Q(".63")) < Q(".001")
    print("finite a>=12 secondary tail OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    pair()
    setup()
    few_singles()
    compact()
    unbounded()
    principal()
    secondary()
    assert 4*Q(".26")-Q(".51")*Q("1.45")-Q(".25") == Q(".0505")
    print("finite strict margin > .0505/r for y>=2")
