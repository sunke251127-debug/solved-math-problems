"""09-mid.md。中段有限参数盒、主弧和次根的有理数核验。"""
from fractions import Fraction as Q
from functools import cache
from two_derivative_middle import (
    down, up, lo_sqrt, hi_sqrt, exp_box, cos_lower, hyper,
)


PI0, PI1 = Q("3.14"), Q(22, 7)
K, P = Q(88), Q(25)
ONE = Q(1)
ROWS = (
    ".228 .061 .0085 .0079 .0019 .044 .694 .012 .492 .165 1.24 .875 .65 6.8 .12 6 .19",
    ".219 .057 .0056 .0047 .0023 .055 .371 .011 .487 .206 1.45 .99 .74 12.5 .248 7 .18",
    ".213 .052 .0066 .0026 .0027 .068 .276 .010 .478 .263 1.60 .49 .34 3.9 .34 7 .17",
    ".233 .0595 .0096 .0019 .0033 .077 .238 .0111 .464 .285 1.71 .261 .162 1.4 .41 7 .158",
)
CAPS = tuple(tuple(map(Q, s.split())) for s in ROWS)
CUTS = (0, 30, 62, 85, 103)


@cache
def ex(x):
    return exp_box(x)


@cache
def geom(h):
    if h == 0:
        return ONE, ONE, ONE, ONE
    a, b = ex(h)
    l, r = down(h/(b-1)), up(h/(a-1))
    return l, r, down(l*(l+h)), up(r*(r+h))


@cache
def ep(e):
    return (hi_sqrt(e*e/(1-e*e)), hi_sqrt(e*e/(1-2*e*e)))


def ceil6(x):
    return -(-x*10**6//1)


def params(a, A, v, v1):
    """a..A, v..v1，返回 b,c,omega,g 等的有向端点。"""
    H, h0 = 2*A*v1, 2*a*v
    g, _, o, _ = geom(H)
    _, G, _, O = geom(h0)
    G1 = geom(H)[1]+H
    g0 = geom(h0)[0]+h0
    fl, _, bl, _ = hyper(a)
    _, fu, _, bu = hyper(A)
    b, B0 = bl-(G1-1), bu-(g0-1)
    c, C = down(o-1/fl**2), up(O-1/fu**2)
    L = up(B0*B0+C)
    F, F1 = down(g*fl), up(G*fu)
    assert 0 < b <= B0 and 0 < c <= C and 0 < F <= F1
    cap = min(up(G1/b), hi_sqrt(F1*F1/(F1*F1+200)))
    return H, h0, G1, g0, o, O, G, b, B0, c, C, L, F, cap


def compact():
    maximum = [[Q(0)]*15 for _ in CAPS]
    count = [0]*4
    for j in range(44, 450):
        a, A = Q(j, 25), Q(j+1, 25)
        for z in range(4):
            v, v1 = Q(z, 100), Q(z+1, 100)
            H, h0, G1, g0, o, O, G, b, B0, c, C, L, F, cap = params(a, A, v, v1)
            assert cap < CAPS[-1][14]
            Lh = hi_sqrt(L)
            base = up(2*(ex(H)[1]-1)/(1-ex(-2*a)[1]))
            atom = up(ex(-a)[1]*A**3*v1/F)
            for i in range(CUTS[-1]):
                l, e = Q(i, 250), min(Q(i+1, 250), cap)
                if l >= e:
                    break
                r = int(i >= 30)+int(i >= 62)+int(i >= 85)
                count[r] += 1
                d, B = ep(e)
                v0 = down(o+l*(c+b*b*(1-e*e)))
                V = up(O+e*(C+B0*B0*(1-l*l)))
                m = down(g0+a-min(B0*e, G1))
                M = up(G1+A-b*l)
                q = min(1/K, up(20*d/F))
                h2 = up(q/v0)
                h = hi_sqrt(h2)
                assert 0 < v0 <= V and 0 < m <= M
                nu = up(base*e/(1+e+base*e))
                p = up(O+(B+B**3)*L)
                c4 = (6*O*G1**2+B*A*A*L+4*B**3*A*L*Lh
                      +(9*B**3+27*B**5+15*B**7)*L*L)
                c3 = (max(O*(G1+G)+e*atom+3*e**3*L*Lh, (1+2*e*e)*e*A*L)
                      +(B**3+3*B**5)*L*Lh)
                x0 = ((1-q)*(1-e*d*d*(C+e*e*B0*B0)/v0)/2-B*B*L*h2)
                x1 = ((O/2+H*H/12)*O/2
                      +e*(1-l*l/(1-l*l))*L*A*A/24)*h2/v0
                ph = (1+B)*B*Lh
                d0, d1, d2 = 2*G1-h0+ph, G1+ph, A+H+B*B*Lh
                phase = max(d0, hi_sqrt((1-nu)*d1*d1+nu*d2*d2))
                val = (phase*h, c3*h/(6*v0), c4*h2/(24*v0), x1,
                       c3*h2/(6*m), (O+B*L)*h/m, M*h, (O+p)*h2/2, -x0,
                       V/(m*m), (G1+A+B*Lh)/m, A*A*q/o, L*q/o, A*A*V*q/(o*o), e)
                for n, x in enumerate(val):
                    lim = CAPS[r][n]
                    assert x <= (-lim if n == 8 else lim), (a, v, l, n, float(x))
                    if x > maximum[r][n] or count[r] == 1:
                        maximum[r][n] = x
    for n, row in zip(count, maximum):
        print("parameter boxes", n, "ceilings *10^6", *(ceil6(x) for x in row))


def principal():
    for row in CAPS:
        phi, c3, c4, x1, p2, d, m, a0, x0, a1, Q0, A, J, B, e, xmax, c = row
        n = 256
        s = t = r = Q(0)
        for i in range(int(xmax)*n):
            l, x = Q(i, n), Q(i+1, n)
            lo = down(ex(-(Q(".5")+a0)*x*x-c4*x**4)[0])
            hi = up(ex(max(-x0*x*x+x1*x**4, -x0*l*l+x1*l**4))[1])
            v = phi*x+c3*x**3
            w = down(cos_lower(v))
            y = 1+p2*x*x
            assert 1 < y < 2
            res = down((lo*(1+w)-hi*(1-w))/2)
            if res > 0:
                z = res*l*l/2*(2-y)**2*max(0, 1-(m*x*y)**2/12)
            else:
                z = res*x*x/2*y*y
            z -= hi*(d*d*x**4/8+d*x**3*y*min(1, v)/2)
            s += res
            r += hi
            t += z
        s, r, t = s/n, r/n, t/n

        def t1(w):
            # 积 w^2 g(w)。
            z = 1+w*w/K
            return K**2/(2*w)*(z**-41/41-z**-42/42)

        def t2(w):
            # 积 w^5 g(w)。
            z = 1+w*w/K
            return K**3/2*(z**-40/40-2*z**-41/41+z**-42/42)

        assert c < 2*(1-e*e/(1-e*e))*(1-1/K)/PI1**2
        c0, c1, c2 = Q(".993"), Q(".95"), Q(".63")
        term0 = (1+c*xmax*xmax)*ex(-c*xmax*xmax)[1]/(2*xmax*c*c)
        if e == Q(".12"):
            assert 3*J/2 < 1-1/K
            factor = ONE
        else:
            y = K*Q(".12")
            factor = Q(".01")
            assert 3*J/(2*(1+y*J)) < 1-1/K
            assert hi_sqrt(1+y*J)**3*ex(-(1-1/K)*y)[1] < factor
        term1 = t1(PI0*c0/hi_sqrt(A))/c0**3*factor
        term2 = t2(PI0*3*c1/(2*hi_sqrt(A)))*(hi_sqrt(B)/(PI0*3*c1*c1/2))**3
        term3 = t2(c2*P/(2*hi_sqrt(A)))*(hi_sqrt(B)/(c2*c2*P/2))**3
        tail = (term0+term1+term2+term3)/lo_sqrt(1-2*e*e)
        zlo = s-tail/xmax**2
        zhi = r+tail/xmax**2
        delta = t-tail*Q0**2/2
        slack = delta/a1-Q(".51")*zhi
        assert zlo > Q("1.09") and zhi < Q("1.32")
        assert slack > Q(".06")
        print("primary *10^6", e, ceil6(tail), -ceil6(-zlo), ceil6(zhi),
              -ceil6(-delta), -ceil6(-slack))


def second_box(a, A, v, v1, l, u):
    H, h0, G1, g0, o, O, G, b, B0, c, C, L, F, cap = params(a, A, v, v1)
    e = min(Q(".41"), u, cap)
    if l >= e:
        return
    V = up(O+e*(C+B0*B0*(1-l*l)))
    d, B = ep(e)
    base = up(2*(ex(H)[1]-1)/(1-ex(-2*a)[1]))
    nu = up(base*e/(1+e+base*e))
    root = lo_sqrt(1-2*e*e)
    freq = Q(".95")
    z = up((1+nu*2*e/(1-e))/root*hi_sqrt(V/o)/freq)
    ampl = up(2/(F*lo_sqrt(1-e*e)))
    r0 = max(K, down(F/(20*d)), down(1/e))
    y0 = max(1, l*r0, down(F*lo_sqrt(1-e*e)/20))
    cut = Q(".005")
    maxerr = Q(".98")

    def try_cut(i):
        alpha = Q(i, 20)
        w = down(freq*alpha*lo_sqrt(o*r0/L))
        if w < Q("1.1"):
            return
        co = cos_lower(alpha)
        f = max(1+min(co, co/root), (1-e*e/(1-e*e))*(1+co))
        margin = (f-ampl*(1+2/r0))*y0
        if margin <= 0:
            return
        inner = z*Q("1.29")*ex(-min(60, down(margin)))[1]
        if inner >= maxerr:
            return

        def tail(r):
            x = down(w*lo_sqrt(r/r0))
            if x <= 1:
                raise ArithmeticError("contracted frequency lost its lower bound")
            return z*K/(84*x)*(1+x*x/K)**(-42)

        if r0*tail(r0) < cut:
            return inner, i, 0
        r = r0
        for j in range(1, 100):
            r = up(r*Q("1.05"))
            if r*tail(r) < cut:
                break
        else:
            return
        top = inner
        for h in (r0, r):
            arg = up(ampl*e*(h+2))
            if arg > 60:
                return
            top = max(top, inner+tail(h)*ex(arg)[1])
        if top < maxerr:
            return top, i, j

    hint = min(44, 11+(a-Q("1.76"))*10//1)
    for i in sorted(range(10, 52), key=lambda h: abs(h-hint)):
        res = try_cut(i)
        if res:
            return res
    raise AssertionError((a, v, l, F, e))


def secondary():
    worst = jumps = count = 0
    for ia in range(8, 90):
        a, A = max(Q("1.76"), Q(ia, 5)), Q(ia+1, 5)
        for v in (Q(0), Q(".02")):
            for k in range(26):
                ok = second_box(a, A, v, v+Q(".02"), Q(2*k, 125), Q(2*k+2, 125))
                if ok:
                    err, i, j = ok
                    count += 1
                    jumps = max(jumps, j)
                    worst = max(err, worst)
    # H theta > 1 的余弧。
    assert 1-Q("1.44")**2/12 > Q(".82")
    assert Q("1.44")**2/(Q(".63")**2*Q(".82")) < 7
    e = Q(".41")
    assert (1+e)/(1-e)/lo_sqrt(1-2*e*e)*hi_sqrt(Q(50)/Q(".82"))/Q(".63") < 40
    w = Q(".63")*P/2
    z = 1+w*w/K
    assert 7*40*K**2/(2*w)*(z**-41/41-z**-42/42) < Q(".000001")
    assert hi_sqrt(K*PI1/168) < Q("1.29")
    print("secondary boxes", count, "max jumps", jumps, "ceiling *10^6", ceil6(worst))


def common():
    _, fu, _, bu = hyper(Q("1.76"))
    assert 1-bu*fu/lo_sqrt(200) > Q(".88")
    assert (K+1)/(K+2) > Q(".98") and 1-1/K > Q(".98")
    assert (1-Q(".51")/K)**2 < 1-1/K
    assert Q("1.09")*Q(".98")-Q(".98") > Q(".006")/K
    assert 2*Q(".006") < Q(".06")
    # 三段余弧的几何因子。
    assert (1-(3*PI1/(2*P))**2/6) > Q(".993")
    assert (1-Q(".5")**2/6) > Q(".95") and Q(2)/PI1 > Q(".63")
    assert 9*PI1**2/(2*P**2) < Q("3.52")/(P+Q("3.52"))
    z = (PI1/Q("1.76"))**2
    assert ex(Q(".4")*z)[1] < 1+(1-(PI1/P)**2/6)**2*z
    print("reference constants and sinc bounds OK")


def few():
    assert 1/lo_sqrt(1-1/K**2) < Q("1.001")
    assert Q("1.001")*(1+2/K) < Q("1.025")
    assert hyper(6)[0]*ex(Q("-.48"))[0] > Q("20.02")
    assert 1+Q(".48")/2+Q(".48")**2/12 < Q("1.26")
    g = Q(".76")
    om = Q(".98")
    assert 1-Q(".48")**2/12 > om
    assert Q(".48")/om < Q(".49")
    assert Q(".49")+1/g < Q("1.81")
    assert (1-1/K)/(Q("1.26")+4/K)**2 > Q(".57")
    assert 4*Q(".57") > Q("1.81")
    assert ex(Q("1.81")**2/(2*Q(".57")*K))[1] < Q("1.034")
    assert 1/(2*om*(1-hi_sqrt(2/K)/g)) < Q(".65")
    assert 1+Q(".49")*hi_sqrt(2/K) < 2*Q(".65")
    assert 1+(Q("1.001")*(1+1/K))**2 < Q("1.43")**2
    assert 1+(K/(K-1))**2 < Q("1.43")**2
    pr = 4*Q("1.001")*6*Q("1.43")/(P*g*(1-ex(Q("-3.52"))[1])*K)
    assert pr < Q(".022")
    assert Q("1.034")*Q("1.022")*Q("1.001")/lo_sqrt(Q(".98")) < Q("1.07")
    coth = (ex(2)[0]+1)/(ex(2)[0]-1)
    worst = Q(1)
    for j in range(44, 150):
        fl = hyper(Q(j, 25))[0]*geom(Q(2*(j+1), 25*25))[0]
        assert fl > Q("1.025")
        b = hyper(Q(j+1, 25))[3]
        mu = Q("1.26")+Q("1.02")*b
        low = 1-(Q(".65")*(Q("1.43")*(1+2*b*b)+mu*mu)+Q(".49")*mu)/K
        x = ex(Q("2.05")/fl)[1]
        worst = min(worst, low-Q("1.07")*coth*(x-1)/(x+1))
    assert worst > Q(".06")
    print("few singles: margin floor *10^6", -ceil6(-worst))


def large():
    a = Q(18)
    c = Q(".136")
    e = Q(".16")
    B = Q(".165")
    assert 1/a+2/P < c and c/(1-c) < e
    assert 1/lo_sqrt(1-2*e*e) < Q("1.028") and Q("1.028")*e < B
    assert (1-c)**2*(1-e*e) > Q(".72")
    assert c+(1+e)/a**2 < Q(".14")
    assert 20/(Q(".499")*lo_sqrt(1-2*c)) < 48
    assert (1-ex(-2*a)[1])/2 > Q(".499")
    h2 = 48*ex(-Q(".92")*a)[1]
    R = 48*a*a*ex(-Q(".84")*a)[1]
    assert R < Q(".0043")
    assert 48*Q(".14")*a**4*ex(-Q(".76")*a)[1] < 1
    assert 1+c+B < Q("1.31")
    assert Q("1.028")*(1+B*B) < Q("1.5")*Q(".72")
    assert Q("1.028")*(1+4*B**2+3*B**4) < Q("1.7")*Q(".72")
    assert Q("1.028")*(1+13*B**2+27*B**4+15*B**6) < 2*Q(".72")
    # 四阶复合界及相位振幅代入第二组。
    assert 1+2/P+B**2 < Q("1.2") and 2*c+(1+B)*B < Q("1.2")
    assert (Q(1, 4)/a**2+(2/P)**2/24) < Q(".07")
    assert Q(1, 24) < Q(".07")*Q(".72")
    assert Q(".5")*(1-h2)*(1-e**2/(1-e**2)*(1/a**2+e**2)/Q(".72"))-B**2*R > Q(".49")
    sqr = hi_sqrt(R)
    vals = (Q("1.2")*sqr, Q("1.7")*sqr/6, 2*R/24, Q(".07")*R,
            Q("1.7")*h2/6, Q("1.5")*hi_sqrt(Q(".14")*h2),
            Q("1.14")*sqr, Q("1.25")*h2)
    assert all(x < b for x, b in zip(vals, CAPS[1]))
    F = Q(".499")*ex(Q(".92")*a)[0]/a
    assert F*lo_sqrt(1-e*e)/20 > 1000
    assert 2*(1+2/K)/(F*lo_sqrt(1-e*e)) < Q(".001")
    assert (1+e)/(1-e)/lo_sqrt(1-2*e*e) < Q("1.5")
    assert 1+Q("1.028")*cos_lower(Q(2)) > Q(".55")
    assert (Q("1.5")/Q(".63")*Q("1.29")*hi_sqrt(1+1000*R)
            *ex(-60)[1] < Q(".98"))
    w = Q("1.26")/sqr
    assert w > 19
    assert Q("1.5")/Q(".63")*hi_sqrt(Q(".14"))*K/(84*Q("1.26")**2) < 1
    assert a**3*ex(Q(".12")*a)[1]*w*(1+w*w/K)**-42 < Q(".001")
    assert Q(".12")+3/a+(Q(".42")-1/a)*(1-84*19**2/(K+19**2)) < 0
    print("a>=18: derivative, moment and secondary bounds OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    common()
    few()
    large()
    compact()
    principal()
    secondary()
    print("G>D_k: p>=25, k>=88, r/2<=u<=3r/4, 50<=lambda<=100 k^2")
