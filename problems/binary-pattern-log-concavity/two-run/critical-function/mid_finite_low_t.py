"""09-long-roots.md。格点倾斜主次根比较，标准库有理数外包。"""
from fractions import Fraction as Q
from functools import cache
from two_derivative_middle import (
    down, up, lo_sqrt, hi_sqrt, exp_box, cos_lower, hyper,
)


Y = Q("2.5")
PI0, PI1 = Q("3.14"), Q(22, 7)
UNIT = Q(1)
N = 256
NS = 64


def fl(x):
    return x*10**6//1


def ce(x):
    return -fl(-x)


def up_exp(x):
    return up(exp_box(max(-64, up(x)))[1])


def low_exp(x):
    return down(exp_box(down(x))[0])


@cache
def params(a, A):
    H = 2*A/25
    g = 1-H/2
    G = 1+H/2+H*H/12
    o = 1-H*H/12
    _, f, _, b = hyper(A)
    L = up(1-1/f**2+b*b)
    e = hi_sqrt(f*f/(f*f+200))
    d = hi_sqrt(e*e/(1-e*e))
    B = hi_sqrt(e*e/(1-2*e*e))
    V, m = up(1+e*L), down(1+a-b*e)
    nu0 = up(2*(up_exp(H)-1)*e/((1-up_exp(-2*A))*(1+e)))
    nu = up(nu0/(1+nu0))
    K1 = up((G+1)/6)
    K0 = down(o*(1+g)/6)
    K5 = up(G**3/5)
    t = hi_sqrt(L)
    c3 = (B**3+3*B**5)*L*t
    ca = up((e*up_exp(-a)*A**3/(25*Q(".997"))+3*e**3*L*t+c3)/6)
    cb = up(((1+2*e*e)*e*A*L+c3)/6)
    err = up(b*(Q(".034")+e*e)+B*B*t)
    r0, r1 = 1+err, g-err
    assert 0 < m and 0 < r1 and e < Q(".151") and B/e < Q("1.025")
    return H, G, o, L, e, d, B, V, m, nu, K0, K1, K5, ca, cb, r0, r1


def tail_second():
    def it(c, a):
        return 34*hi_sqrt(34)/(30*c*a)*(1+c*a*a)**-15
    c = it(Q(".99"), 1)+it(Q(".90"), Q("1.35"))+it(Q(".40"), Q("5.43"))
    assert c*Q("1.3") < Q(".00030")


def tail_primary(V, e):
    def it(c, w):
        z = 1+c*w*w/34
        return 34**2/(2*c*c*w)*(z**-14/14-z**-15/15)
    u = it(Q(".99"), down(5/hi_sqrt(V)))
    u += it(Q(".90"), down(Q("1.35")*lo_sqrt(34)))
    u += it(Q(".40"), down(Q("5.43")*lo_sqrt(34)))
    return up(u*V*hi_sqrt(V)/lo_sqrt(1-2*e*e))


def primary(a, A, K, R):
    H, G, o, L, e, d, B, V, m, nu, K0, K1, K5, ca, cb, r0, r1 = params(a, A)
    q = UNIT/K
    h = hi_sqrt(q/o)
    d3 = up((1+2*q)*K1+(1+q)*ca)
    dt = up(q*(K1+ca)/(o*m))
    du = up(q*cb/(o*m))
    dxi, dm = up((1+B*L)*h/m), up((G+A)*h)
    X0 = down((1-e*d*d*L/o)/2-B*B*L*h*h)
    X1 = up((Q(".25")+H*H/24+e*L*A*A/24)*h*h/o)
    X2 = up((1+2*q+(1+q)*(B-e+e**3)*L/o)/2)
    k = down(o*(1-H*H*h*h*25/12)/V)
    assert 5*H*h < PI0 and k > 0 and 25*dt < 1
    vals = [Q(0)]*3
    for j in range(5*N):
        l, x = Q(j, N), Q(j+1, N)
        if A <= Q(".28"):
            t0 = (1+x*x/K)**(-(K+2)//2)
            t1 = (1+x*x/R)**(-(R+2)//2) if R else low_exp(-x*x/2)
            a0 = down(min(t0, t1)*low_exp(-(1+q)*B*L*x*x/(2*o)))
            a1 = up((1+k*l*l/K)**(-K//2)*up_exp(B*B*L*h*h*x*x))
            a2 = up(a1*up_exp(q*(1+B*L)*x*x/(2*o)))
        else:
            a0 = low_exp(-X2*x*x)
            a1 = up_exp(max(-X0*u*u+X1*u**4 for u in (l, x)))
            a2 = up(a1*up_exp(q*x*x/2))
        dp = max(0, K0-K5*h*h*x*x)-(1+q)*cb
        pp = up(max(0, r0-dp*(l*l/V if dp >= 0 else x*x/o))*h*x)
        pm = up(max(0, d3*x*x/o-r1)*h*x)
        pn = up(max(0, d3*x*x/o+A-r1)*h*x)
        w = down((1-nu)*cos_lower(max(pp, pm))+nu*cos_lower(max(pp, pn)))
        lo = down(((1+w)*a0-(1-w)*a1)/2)
        tl, tu = 1-dt*x*x, 1+du*x*x
        ws = min(1, pp) if pm <= PI0 else UNIT
        if pn > PI0:
            ws += nu*(1-ws)
        if dm*x*tu > PI0:
            ws = UNIT
        if lo > 0:
            z = lo*l*l/2*tl*tl*max(0, 1-(dm*x*tu)**2/12)
        else:
            z = lo*x*x/2*tu*tu
        z -= a2*(dxi**2*x**4/8+dxi*x**3*tu*ws/2)
        vals[0] += lo
        vals[1] += a1
        vals[2] += down(z)
    tail = tail_primary(V, e)
    ratio = up((G+A+B*hi_sqrt(L))/m)
    lo, hi, delta = vals
    lo, hi = lo/N-tail/25, hi/N+tail/25
    delta = delta/N-tail*ratio**2/2
    gap = delta*m*m/V-Q(".504")*hi
    print("primary", a, A, K, R, fl(lo), ce(hi), fl(delta), ce(tail), fl(gap))
    return lo, hi, gap


@cache
def gr(l):
    return up(min((1+Q(".99")*l*l/34)**-16, up_exp(-Q(".332")*l*l)))


def secondary(a, A):
    H, G, o, L, e, d, B, V, m, nu, K0, K1, K5, ca, cb, r0, r1 = params(a, A)
    q = Q(1, 34)
    d3 = up((1+2*q)*K1+(1+q)*ca)
    zeta = up(2*nu*e/(1-e))
    factor = hi_sqrt(V/(1-2*e*e))
    alpha = up((1+q)*B*L/2)
    shift = up(8*(1+q)*B*hi_sqrt(L)/e)
    assert factor*(1+zeta+Q(".007")) < Q("1.3")
    assert Q(".332")-alpha > Q(".12") and d3 < 1 and shift < 16
    assert r0 < 2 and 0 < r1 and (1+q)*cb < 1
    val1 = val2 = Q(0)
    for j in range(NS*14):
        l, w = Q(j, NS), Q(j+1, NS)
        g = gr(l)
        ga = min(up(g*up_exp(alpha*w*w)), up_exp(-(Q('.332')-alpha)*l*l))
        dp = max(0, K0-K5*min(1, w*w*q))-(1+q)*cb
        pp = up(max(0, r0-dp*(l*l if dp >= 0 else w*w)))
        pm = up(max(pp, d3*w*w-r1))
        pn = up(max(pm, d3*w*w-r1+A))
        ps = w*w*((1-nu)*pm*pm+nu*pn*pn)/2
        a1 = (1+q)*Y*B/e*L*w*w/2
        c = q*w**4/8+Q("1.02")*e*w*w+2*Q("1.02")**2*e*Y
        val1 += up(ps*g+a1*(g+ga)+(2*nu*Y/(1-e)+c*(1+zeta))*ga)
        val2 += up(ga*(q*w*w*(pm+shift)**2/2+nu*(1+e)/(1-e)))
    total = factor*(val1/NS+Q(".01"))
    sign = factor*(val2/NS+Q(".01"))
    err = Q("2.02")*(up_exp(-5)*total+Q(".00030"))
    print("secondary", a, A, ce(total), ce(sign), ce(err))
    return total, sign, err


def common():
    # 倾斜方程及 F 的下界。
    H = Q(".184")
    assert Q(".36")*(Q("2.5")+Q(4, 34))+Q(".18")**2/3 < Q(33, 34)
    assert Q("1.15") > Q(35, 34)*(1+H/2+H*H/12)
    for a in (Q(".18"), Q("2.3")):
        assert a/(3+a*a) > Q(1, 25)+a/Q(1875)
    for a in (Q(".25"), Q("2.3")):
        assert a/(6+a*a) > Q(1, 25)+a/Q(3750)
    assert 1/(4*(1/(6+Q(".25")**2)-Q(1, 3750))) < Q("1.52")
    assert low_exp(-Q("1.52")/625) > Q(".997")
    assert 5/(low_exp(5)-1) < Q(".034")
    assert 1/lo_sqrt(1-Q(".151")**2) < Q("1.02")
    assert up_exp(-5) < Q(".007")
    assert (1+Q(".007"))/(1-Q(".007")) < Q("1.02")
    # 余弧。
    o = 1-H*H/12
    assert o*(1-Q(".25")**2/12) > Q(".99")
    assert o*(1-Q(1, 12)) > Q(".90")
    assert o*4/PI1**2 > Q(".40")
    assert Q(".25")/H > Q("1.35") and 1/H > Q("5.43")
    assert up_exp(2*Q(".332")*34/33) < Q("1.99")
    tail_second()
    # 10 倍六次矩的高斯尾，w^6 <= w^7/14。
    b = Q(".12")
    t = b*14**2
    assert 10*up_exp(-t)*(t**3+3*t*t+6*t+6)/(28*b**4) < Q(".01")
    # 次根符号及偶行补差。
    assert Q(".28") < Q(".25")*Q("1.16")
    cap = params(Q(".28"), Q(".45"))[4]
    assert (1-cap)/(1+cap) > Q(".85")
    assert Q(".25")*Q(".985")+1 < Q(".85")*(1+Q(".985"))
    factor = Q("2.02")*Q("1.32")
    assert factor*5*up_exp(-5) < Q(".09")
    assert factor*8*up_exp(-8) < Q(".0072")
    assert Q(8, 5)*up_exp(-3) < Q(".08")
    assert Q(".0072")+Q(".08")*Q(".034")+Q("2.02")*Q(".00030") < Q(".011")
    # F<1 的附加代价。
    fac = Q("2.02")*Q("1.29")
    for r, cp in ((50, Q(".012")), (100, Q(".022"))):
        assert fac*2*Q("1.52")/625*(r+2)*Y*up_exp(-5)/Q(".997") < cp
    assert up_exp(2*Q("1.52")/625)-1 < Q(".005")
    assert Q(".005")*Q(37, 36) < Q(".009")
    assert up_exp(-5/Q("1.009")) < Q(".008")
    assert 1/(2*lo_sqrt(50)) < Q(".071") and Q(".071")/36 < Q(".002")
    assert Q("1.21")*Q(".071") < Q(".086")
    assert Q("1.35")+Q(".071")**2/25 < Q("1.351")
    assert up_exp(2*Q("1.351")*Q("1.52")/25) < Q("1.18")
    u = Q("1.009")**2*Q("1.18")*Q("1.008")**2/Q(".998")
    assert fac*Q("1.52")/1250*u*Q("26.086") < Q(".102")
    assert Q(".997")*(Q("1.35")*25-1) > 32
    assert 3*10**13*32*exp_box(-64)[1] < Q("1e-11")
    print("common: F>.997; parity .09; shift .012, .022, .102")


def main():
    common()
    print("units 10^-6; primary: a A r_min r_max(0=infinity) Z- Z+ Delta- tail+ gap-")
    print("secondary: a A total+ sign+ error+")
    limits = tuple(map(Q, (".18", ".28", ".45", ".70", "1", "1.5", "1.9", "2.3")))
    gaps = tuple(map(Q, (".050", ".110", ".166", ".078", ".27", ".57", ".82", "1.25", ".84")))
    errors = tuple(map(Q, (".030", ".034", ".041", ".056", ".104", ".191", ".523")))
    offset = 0
    for i, (a, A) in enumerate(zip(limits, limits[1:])):
        total, sign, err = secondary(a, A)
        assert err < errors[i]
        if i <= 1:
            assert sign < Q(".28")
        ranges = ((34, 50), (50, 100), (100, 0)) if i == 0 else ((34, 0),)
        for j, (K, R) in enumerate(ranges):
            lo, hi, gap = primary(a, A, K, R)
            assert lo > Q("1.16") and hi < Q("1.32")
            assert gap > gaps[offset]
            extra = Q(0)
            if i == 0:
                assert hi < Q("1.29")
                extra = (Q(".012"), Q(".022"), Q(".102"))[j]
            if i > 1:
                extra = Q(".09")
            assert gaps[offset] > errors[i]+extra
            offset += 1
    print("all checks passed")


if __name__ == "__main__":
    main()
