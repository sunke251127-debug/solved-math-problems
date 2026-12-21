"""07-derivative-middle.md 的有理常数。仅用标准库、整数和 Fraction。"""
from fractions import Fraction as Q
from functools import cache
from math import isqrt, factorial

SCALE = 10**16


def down(x):
    return Q(x*SCALE//1, SCALE)


def up(x):
    return -down(-x)


def lo_sqrt(x):
    assert x >= 0
    return Q(isqrt(x*SCALE**2//1), SCALE)


def hi_sqrt(x):
    return lo_sqrt(x) + Q(1, SCALE)


def exp_box(x):
    """0<=x<=64。先缩小 64 倍，再用逐次平方复原。"""
    x = Q(x)
    if x < 0:
        a, b = exp_box(-x)
        return 1/b, 1/a
    assert 0 <= x <= 64
    t = x/64
    term = ans = Q(1)
    for i in range(1, 19):
        term *= t/i
        ans += term
    lo, hi = down(ans), up(ans + term*t/(19-t))
    for i in range(6):
        lo, hi = down(lo*lo), up(hi*hi)
    return lo, hi


def cos_lower(x):
    """0 到 3 用到 x^10 的下界，之后直接用 -1。"""
    assert x >= 0
    if x > 3:
        return Q(-1)
    return max(Q(-1), sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(6)))


@cache
def hyper(a):
    a = Q(a)
    l, h = exp_box(a)
    return (down((l-1/l)/(2*a)), up((h-1/h)/(2*a)),
            down(a*(h*h+1)/(h*h-1)-1), up(a*(l*l+1)/(l*l-1)-1))


def common():
    al = Q("1.8")
    fl, fu, bl, bu = hyper(al)
    assert bu < Q(".92")
    assert fl > Q("1.63") and bu*fu/lo_sqrt(800) < Q(".1")
    fu = hyper(Q("4.3"))[1]
    assert fu*fu/(fu*fu+800) < Q(".31")**2
    assert hyper(Q("4.3"))[2]*Q(".31") > 1
    assert Q(1, 1)/lo_sqrt(1-2*Q(".31")**2) < Q("1.12")
    assert 2*Q(126, 124)/lo_sqrt(1-Q(".31")**2) < Q("2.14")
    assert 1-2*Q(".31")**2 > Q(".89")*(1-Q(".31")**2)
    assert Q(".89")*2*Q(123, 124) > Q(".17")*Q(22, 7)**2
    # log(1+theta^2)/theta^2 >= .4, theta <= pi/1.8
    h = (Q(22, 7)/al)**2
    assert exp_box(Q(".4")*h)[1] < 1+h
    print("common: a>1.8, e<.31, B/e<1.12, 2U/y<2.14/phi")


def few_singles():
    assert Q(1, 1)/lo_sqrt(1-Q(1, 62)**2) < Q("1.001")
    assert Q("1.001")*Q(126, 124) < Q("1.018")
    assert Q("1.001")*Q(125, 124)*2 < Q("2.02")
    assert hyper(Q("6.3"))[0] > Q("40.04")
    assert 1+Q("2.02")**2 < Q("2.26")**2
    assert exp_box(Q(1, 246))[1] < Q("1.005")
    assert Q("1.005")*Q("1.001")/lo_sqrt(Q(".99")) < Q("1.012")
    ex = exp_box(4)[0]
    coth2 = (ex+1)/(ex-1)
    ends = tuple(map(Q, ("1.8", "2.4", 3, 4, 5, "6.3")))
    for a, c in zip(ends, ends[1:]):
        b = hyper(c)[3]
        phi = hyper(a)[0]
        lower = 1-Q("1.03")/248*(Q("2.26")*(1+2*b*b)+(1+Q("1.02")*b)**2)
        ex = exp_box(Q("4.072")/phi)[1]
        upper = Q("1.012")*coth2*(ex-1)/(ex+1)
        assert lower-upper > Q(".03")
        print("y<=2", a, c, "margin floor *10^6", (lower-upper)*10**6//1)


def grid():
    # a 步 1/25，e 步 1/250。以下所有不等式显式向外放宽。
    caps = tuple(map(Q, (".20", ".055", ".0023", ".0055", ".060", ".58",
                         ".010", "1.60", ".25", ".64", ".50", "6.2")))
    maxima = [Q(0)]*len(caps)
    count = 0
    for j in range(45, 300):
        al, au = Q(j, 25), Q(j+1, 25)
        fl, _, bl, _ = hyper(al)
        _, fu, _, bu = hyper(au)
        Ll = al*al-2*hyper(al)[3]
        L = au*au-2*hyper(au)[2]
        assert 0 < Ll < L
        cap_e = min(Q(".31"), up(1/bl), hi_sqrt(fu*fu/(fu*fu+800)))
        for i in range(78):
            el, e = Q(i, 250), min(Q(i+1, 250), cap_e)
            if el > e:
                continue
            count += 1
            d = hi_sqrt(e*e/(1-e*e))
            B = hi_sqrt(e*e/(1-2*e*e))
            h2 = min(Q(1, 124), up(20*d/fl))
            h = hi_sqrt(h2)
            vl = down(1+el*(Ll-hyper(al)[3]**2*e**2))
            vu = up(1+e*(L-hyper(au)[2]**2*el**2))
            ml, mu = down(1+al-min(bu*e, 1)), up(1+au-bl*el)
            assert 1 <= vl <= vu and 1 < ml <= mu
            sv, sl = lo_sqrt(vl), hi_sqrt(L)
            Q1 = 1+au+B*sl
            P = 1+(B+B**3)*L
            C3 = 2+B*au*L+(4*B**3+3*B**5)*L*sl
            C4 = 6+B*au*au*L+4*B**3*au*L*sl+(9*B**3+27*B**5+15*B**7)*L**2
            vals = ((2+(1+B)*B*sl)*h/sv, C3*h/(6*vl*sv), C3*h2/(6*vl*ml),
                    C4*h2/(24*vl**2), P*h/(sv*ml), mu*h/sv,
                    (1+P)*h2/(2*vl), Q1/ml, vu/ml**2,
                    au*au*h2, L*h2, au*au*vu*h2)
            assert all(v < cap for v, cap in zip(vals, caps)), (j, i)
            maxima = [max(x, y) for x, y in zip(maxima, vals)]
    print("parameter boxes", count, "ceilings *10^6")
    print(*(-(-x*10**6//1) for x in maxima))


def unbounded():
    # a>=12, b>=a-1, e<=1/11, V>=1+.8*e*a^2.
    assert Q(11, 12)**2*(1-Q(1, 11)**2) > Q(".8")
    assert lo_sqrt(120)/12 > Q(".91")
    assert 20/(Q(".91")*Q(".499")) < 46
    assert exp_box(24)[0] > 500
    assert Q(1, 1)/lo_sqrt(1-2*Q(1, 11)**2) < Q("1.02")
    B = Q("1.02")/11
    assert Q("1.02")*(1+B**2) < Q("1.30")*Q(".8")
    assert Q("1.02")*(1+4*B**2+3*B**4) < Q("1.4")*Q(".8")
    assert Q("1.02")*(1+13*B**2+27*B**4+15*B**6) < Q("1.5")*Q(".8")
    assert Q(1, 12)+Q(12, 11) < Q("1.2")
    assert 1+Q(1, 12)+B < Q("1.2")
    assert 2+(1+B)*Q("1.02")*Q(12, 11) < Q("3.3")
    a = Q(12)
    h2 = 46/exp_box(a)[0]
    h = hi_sqrt(h2)
    assert Q("3.3")*h < Q(".20")
    assert Q("1.4")*a*h/6 < Q(".055")
    assert Q("1.4")*h2/6 < Q(".0023")
    assert Q("1.5")*a*a*h2/24 < Q(".0055")
    assert Q("1.30")*h*hi_sqrt(Q("1.2")/a) < Q(".06")
    assert Q("1.2")*a*h < Q(".58")
    assert Q("1.15")*h2 < Q(".010")
    assert Q("1.2")/a < Q(".25")
    assert a*a*h2 < Q(".50")
    assert Q("1.2")*a**3*h2 < Q("6.2")
    print("a>=12: monotone endpoint bounds OK")

def main_integral():
    # 每个长 1/200 的小段上直接放大非负量。
    n = 200
    zlo = zhi = gap = Q(0)

    def exponent(x):
        return -Q(".495")*x*x+Q(".0055")*x**4

    left_val = exponent(Q(0))
    for i in range(7*n):
        l, x = Q(i, n), Q(i+1, n)
        right_val = exponent(x)
        g1 = up(Q("1.12")*exp_box(max(left_val, right_val))[1])
        left_val = right_val
        g0 = down(exp_box(-Q(".51")*x*x-Q(".0055")*x**4)[0])
        w = Q(".20")*x+Q(".055")*x**3
        co = down(cos_lower(w))
        u = 1+Q(".0023")*x*x
        zlo += co*(g0 if co >= 0 else g1)
        zhi += g1
        if co >= 0:
            good = co*g0*l*l/2*(2-u)**2*max(0, 1-(Q(".58")*x*u)**2/12)
            assert u < 2
        else:
            good = co*g1*x*x/2*u*u
        err = g1*(Q(".06")**2*x**4/8+Q(".06")*x**3/2*u*min(1, w))
        gap += good-err
    zlo, zhi, gap = zlo/n, zhi/n, gap/n
    print("main 0..7: scaled 10^6 lower, upper, lower",
          zlo*10**6//1, -(-zhi*10**6//1), gap*10**6//1)
    # 余弧估计取 3.9, 5.85, 1.8
    pi_low = Q("3.14")
    assert pi_low/Q(".8") > Q("3.9")
    assert 3*pi_low/(2*Q(".8")) > Q("5.85")
    assert (3*pi_low/2)**2 > Q("1.8")**2*Q("6.2")
    d = Q(".34")
    t0 = (7/d+1/(7*d*d))*exp_box(-Q(".17")*49)[1]
    b, c = Q("3.9"), Q("5.85")
    u, v = 1+b*b/124, 1+c*c/124
    t1 = 124**2/(2*b)*(u**-59/59-u**-60/60)
    t2 = 124**3/(2*Q("1.8")**3)*(v**-58/58-2*v**-59/59+v**-60/60)
    t = t0+t1+t2
    print("tails: scaled 10^6 ceilings", *(-(-x*10**6//1) for x in (t0, t1, t2, t)))
    assert t < Q(".010")
    assert zlo-Q("1.12")*t/49 > Q("1.12")
    assert zhi+Q("1.12")*t/49 < Q("1.45")
    assert gap-Q("1.12")*Q("1.6")**2*t/2 > Q(".26")
    print("principal: 1.12 < Z < 1.45 and gap > .26")


def secondary():
    assert hi_sqrt(Q(124, 240)*Q(22, 7)) < Q("1.28")
    assert Q("1.12")*Q("1.28")*hi_sqrt(Q(2)) < exp_box(Q(".72"))[0]
    ends = tuple(map(Q, ("1.8", "2.5", 3, 4, 5, 6, 7, 8, 9, 10, 12)))
    cuts = tuple(map(Q, (".8", "1.25", "1.5", "1.8", "2", "2.1", "2.1",
                         "2.1", "2.1", "2.1")))
    assert len(ends) == len(cuts)+1
    assert exp_box(18)[0] > 500
    assert 20/(Q(".499")*lo_sqrt(Q(7, 9))) < 46

    def gamma_tail(w, v):
        return Q("1.12")*hi_sqrt(v)*124/(120*w)*(1+w*w/124)**(-60)

    for a, b, p in zip(ends, ends[1:], cuts):
        f = hyper(a)[0]
        co = cos_lower(p)
        c = 1 + (co if co >= 0 else Q("1.12")*co)
        assert c-Q("2.14")/f > Q(".36")
        L = (b-1)**2+1
        R = Q(124) if a < 6 else Q("4.6")*L
        v = Q("12.5")
        w = p*lo_sqrt(R/L)
        assert w > 4
        tail = R*gamma_tail(w, v)
        assert tail < Q(".10")
        small = Q(0)
        if a >= 6:
            r0 = max(Q(124), exp_box(a)[0]/46 if a >= 9 else Q(124))
            W = p*lo_sqrt(r0/L)
            U2 = 2*(R+2)/(f*lo_sqrt((a-1)**2-1))
            small = gamma_tail(W, v)*exp_box(U2)[1]
            assert small < Q(".10")
        print("secondary", a, b, "tail ceilings *10^6",
              -(-tail*10**6//1), -(-small*10**6//1))
    a = Q(12)
    r0 = exp_box(a)[0]/46
    w = Q("2.1")*lo_sqrt(r0)/a
    assert w > 10
    # R^1/2*a^(3/2)*(1+ca^(-2)*exp(a))^(-60) 从 a=12 起递减。
    assert exp_box(a)[1]/46*gamma_tail(w, Q("1.2")*a) < Q(".10")
    print("a>=12 secondary tail OK")


def final_comparison():
    assert Q(125, 126) > Q(".99")
    assert Q(".51")**2/124 < Q(".02")
    assert Q("1.12")*Q(".985")-Q("1.10") > Q(".125")/124
    assert 4*Q(".26")-Q(".51")*Q("1.45")-Q(".25") == Q(".0505")
    print("final strict margin > .0505/r")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    common()
    few_singles()
    grid()
    unbounded()
    main_integral()
    secondary()
    final_comparison()
