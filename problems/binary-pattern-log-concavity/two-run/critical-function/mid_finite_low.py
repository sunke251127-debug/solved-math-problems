"""08-mid-low.md 在 50 <= lambda <= 200 的格点中段，有理数复核。"""
from fractions import Fraction as Q
from two_derivative_middle import (
    down, up, lo_sqrt, hi_sqrt, exp_box, cos_lower, hyper,
)


P0 = 10000
GU = Q("1.0005")
GL = Q(".9995")
WL = Q(".999999")
E0 = Q(".37")
HMAX = Q(".00088")
GAMMA = Q("1.18")


def setup():
    assert HMAX == Q("8.8") / P0
    assert 1+HMAX/2+HMAX**2/12 < GU
    assert 1-HMAX/2 > GL and 1-HMAX**2/12 > WL
    # a 的两个端点分别用 M > 1.5a 和 M < a。
    _, fu, _, bu = hyper(Q("1.76"))
    assert 1-bu*fu/lo_sqrt(200) > Q(".88")
    fl, _, bl, _ = hyper(Q("4.4"))
    assert (bl-(GU-1))*GL*fl/hi_sqrt(800+fl*fl) > GU
    # a <= 3.72 用 lambda >= 50，a >= 3.72 用 be <= G0。
    _, fu, bl, _ = hyper(Q("3.72"))
    assert fu*fu/(fu*fu+200) < E0**2
    assert (bl-(GU-1))*E0 > GU
    rho = 4*Q("4.4")*E0/lo_sqrt(1-E0**2)/(P0*GL*(1-exp_box(Q("-3.52"))[1]))
    assert rho < Q(".0008")
    v = rho*hi_sqrt((1+E0)/(1-E0))
    assert (1-v)/(1+rho) > Q(".996")
    assert v/(1-v) < Q(".003")
    assert (1+v)/lo_sqrt(1-2*E0**2) < GAMMA
    print("normalization, compact domain and prefix bounds OK")


def compact():
    assert 2*GU < Q("2.003")
    assert 6*GU*GU < Q("6.016")
    caps = tuple(map(Q, (".19", ".053", ".0025", ".0043", ".068", ".49",
                         ".010", "1.62", ".275", "4.5")))
    maxima = [Q(0)]*len(caps)
    count = 0
    for j in range(44, 110):
        al, au = Q(j, 25), Q(j+1, 25)
        fl, _, bl, _ = hyper(al)
        _, fu, _, bu = hyper(au)
        bl -= GU-1
        cl, cu = down(WL-1/fl**2), up(1-1/fu**2)
        L = up(bu**2+cu)
        assert bl > 0 and 0 < cl <= cu
        cap_e = min(E0, up(GU/bl), hi_sqrt(fu*fu/(fu*fu+200)))
        for i in range(93):
            el, e = Q(i, 250), min(Q(i+1, 250), cap_e)
            if el > e:
                continue
            count += 1
            B = hi_sqrt(e*e/(1-2*e*e))
            h2 = Q(1, 124)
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
                    (1+P)*h2/(2*vl), Q1/ml, vu/ml**2, vu)
            assert all(v < cap for v, cap in zip(vals, caps)), (j, i)
            maxima = [max(x, y) for x, y in zip(maxima, vals)]
    print("finite parameter boxes", count, "ceilings *10^6")
    print(*(-(-x*10**6//1) for x in maxima))


def principal():
    # 独立核验 [0,7] 的有限格距振幅，直接放入 .996 的前缀下界。
    n = 256
    bad = good = zlo = zhi = Q(0)
    exp_hi = lambda x: -Q(".495")*x**2+Q(".0043")*x**4
    for j in range(7*n):
        a, x = Q(j, n), Q(j+1, n)
        g0 = down(Q(".996")*exp_box(-Q(".51")*x**2-Q(".0043")*x**4)[0])
        g1 = up(GAMMA*exp_box(max(exp_hi(a), exp_hi(x)))[1])
        w = Q(".19")*x+Q(".053")*x**3
        c = down(cos_lower(w))
        u = 1+Q(".0025")*x**2
        assert u < 2
        zlo += c*(g0 if c > 0 else g1)
        zhi += g1
        if c > 0:
            good += c*g0*a*a/2*(2-u)**2*max(0, 1-(Q(".49")*x*u)**2/12)
        else:
            good += c*g1*x*x/2*u*u
        bad += g1*(Q(".068")**2*x**4/8+Q(".034")*x**3*u*min(1, w))
    gap = (good-bad)/n
    zlo, zhi = zlo/n, zhi/n
    print("0..7: scaled 10^6 lower, upper, lower",
          zlo*10**6//1, -(-zhi*10**6//1), gap*10**6//1)
    assert zlo > Q("1.149") and zhi < Q("1.511") and gap > Q(".313")
    c = Q(".165")
    # theta <= pi/a。
    m = (Q(22, 7)/Q("1.76"))**2
    assert exp_box(Q(".4")*m)[1] < 1+Q(".999")*m
    assert WL*(1-Q(".05")**2/6)**2 > Q(".999")
    assert (1-E0**2/(1-E0**2))*2*Q(123, 124)/Q(22, 7)**2 > c
    t0 = (1+49*c)*exp_box(-49*c)[1]/(14*c*c)
    # 对 T 的整条实轴估计取 w=theta*sqrt(r)/2。
    # 对 theta H<=.1 的弧改用 w=.999 theta*sqrt(r)。
    assert (Q(2, 1)/Q(22, 7))**2*WL > Q(1, 4)
    b = Q("7.9")
    assert Q(".999")*Q("3.14")*lo_sqrt(124)/Q("4.4") > b
    u = 1+b*b/124
    t1 = 124**2/(2*b)*(u**-59/59-u**-60/60)*(hi_sqrt(Q("4.5"))/Q(".999"))**3
    assert Q(".05")/HMAX > 20 and Q(".05")*lo_sqrt(124)/HMAX > 200
    assert 400*Q(124)**2/(2*200)*(1+Q(200)**2/124)**-59/59 < Q(1, 10**100)
    tail = t0+t1+Q(1, 10**100)
    assert tail < Q(".0074")
    print("weighted principal tail: ceiling *10^6", -(-tail*10**6//1))
    assert zlo-GAMMA*tail/49 > Q("1.14")
    assert zhi+GAMMA*tail/49 < Q("1.52")
    assert gap-GAMMA*tail*Q("1.62")**2/2 > Q(".301")
    print("principal: 1.14 < Z < 1.52 and gap > .301")


def secondary():
    q = GAMMA*hi_sqrt(Q("4.5"))/Q(".999")
    for l, h, a in (("1.76", "2.5", ".8"), ("2.5", "4.4", "1.5")):
        l, h, a = Q(l), Q(h), Q(a)
        f = GL*hyper(l)[0]
        e = f/hi_sqrt(f*f+800)
        c = 124*e*(1+cos_lower(a))
        w = Q(".999")*a*lo_sqrt(124/((h-1)**2+1))
        assert c > 1 and w > 4 and cos_lower(a) > 0
        inner = 124*q*Q("1.28")*exp_box(-c)[1]
        outer = 124*q*124/(120*w)*(1+w*w/124)**(-60)
        print("r times secondary:", l, h, "ceilings *10^6",
              -(-inner*10**6//1), -(-outer*10**6//1))
        assert inner+outer+Q(1, 10**100) < Q(".01")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    setup()
    compact()
    principal()
    secondary()
    gap = Q(".301")/Q(".275")-Q(".02")
    top = Q("1.52")+Q(".01")/124
    assert gap/top > Q(".705")
    assert 2*Q(".705")-Q(".705")**2/124 > Q("1.4")
    print("G > 1.4 for 50 <= lambda <= 200, r/2 <= u <= 3r/4")
