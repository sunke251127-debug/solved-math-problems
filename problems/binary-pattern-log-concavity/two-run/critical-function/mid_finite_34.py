"""09-mid-small.md。34 到 87 列的主、次根有理核验。"""
from fractions import Fraction as Q
from functools import cache
from two_derivative_middle import (
    down, up, lo_sqrt, hi_sqrt, exp_box, cos_lower, hyper,
)
from mid_finite_small import geom, params, ep, ex


PI, PI1 = Q("3.14"), Q(22, 7)
ONE = Q(1)
R0, R1 = 34, 88
N = 128
NS = 8
NEGATIVE = {3, 5, 21, 23, 24}
BETA = Q(".93")


def ce(x):
    return -(-x*10**6//1)


def fl(x):
    return x*10**6//1


def expu(x):
    return up(exp_box(max(-64, up(x)))[1])


def expl(x):
    return down(exp_box(down(x))[0]) if x > -64 else Q(0)


def common():
    a = Q("1.72")
    assert 1-Q(1, 34)-Q(35, 34)*hyper(a)[3]*hyper(a)[1]/lo_sqrt(200) > a/2
    a = Q("1.8")
    assert 1-Q(1, 34)-Q(35, 34)*hyper(a)[3]/34 > a/2
    A = Q("9.25")
    H = 2*A/25
    g, gu, o, _ = geom(H)
    F = g*hyper(A)[0]
    G = gu+H
    assert (A-G)*F/hi_sqrt(F*F+1760**2) > G
    a = Q("1.72")
    assert 2*(1+a*a/3)/(1+a*a/6)**2 < 2*o
    assert 1-Q(1, 34) > Q(".97") and (1-Q(".51")/34)**2 < 1-Q(1, 34)
    assert Q(".41")*G**2 < o and Q(".41")**2/(1-Q(".41")**2) < Q(1, 3)
    assert (1-(3*PI1/(2*25))**2/3) > Q(".975")
    assert 9*PI1**2/2 < Q("3.44")*25**2/(25+Q("3.44"))
    assert 1-Q(".5")**2/6 > Q(".95") and 2/PI1 > Q(".63")
    assert 4/PI1**2 > Q(".4") and 2/PI1**2 > Q(".2")
    # e 小于等于 1/r 时的系数。
    d0 = Q(34, 33)
    u = ex(d0)[1]
    assert 2*d0/(u-1/u) > Q(".84") and 2/(u+1/u) > Q(".63")
    assert d0*(1+2/(ex(2*d0)[0]-1)) < Q("1.4")
    assert 1+2/(ex(2)[0]-1) < Q("1.314")
    assert 1/lo_sqrt(1-Q(1, 34**2)) < Q("1.001")
    assert Q("1.001")*Q(36, 34) < Q("1.06")
    assert Q("1.001")*hi_sqrt(1+Q(34, 33)**2) < Q("1.45")
    assert geom(Q(".48"))[0]*hyper(6)[0] > Q("20.02")
    print("common: 1.72<a<9.25, y<=1 => 1.8<a<6")


def small():
    margin = ONE
    for i in range(45, 150):
        a, A = Q(i, 25), Q(i+1, 25)
        H = 2*A/25
        g, gu, o, _ = geom(H)
        G = gu+H
        b = hyper(A)[3]
        F = down(g*hyper(a)[0])
        b0 = H/o
        bd = b0+1/g
        cv = Q(33, 34)/(G+Q(4, 34))**2
        nc = 1/(2*o*(1-hi_sqrt(Q(2, 34))/g))
        assert bd < 4*cv
        assert 1+b0*hi_sqrt(Q(2, 34)) < 2*nc
        assert F > Q("1.06")
        pref = 1+2*(ex(H)[1]-1)*Q("1.45")/(34*(1-ex(-2*A)[1]))
        g1 = expu(bd**2/(68*cv))
        ratio = expu(Q("2.12")/F)
        target = g1*pref*Q("1.001")*(ratio-1)/(ratio+1)/lo_sqrt(Q(".97"))
        if i < 63:
            t = Q("1.031")*b
            val = 1-(b0*t+nc*(Q("1.4")*(1+2*b*b)+t*t))/34-Q("1.314")*target
        else:
            odd = Q(".84")*(1-(b0*b+nc*(1+b*b))/34)
            even = Q(".63")*(1-nc*(Q("1.031")*b)**2/34)
            val = min(odd-Q("1.314")*target, even-target)
        margin = min(margin, val)
    assert margin > Q(".03")
    print("small: 105 boxes, floor *10^6", fl(margin))


@cache
def init(a, A, v, V):
    H, hl, Gu, Gl, ol, ou, gu, b, B, c, C, L, F, cap = params(a, A, v, V)
    gl = geom(H)[0]
    ll = down(b*b+c)
    fl0 = hyper(a)[0]
    sL = hi_sqrt(L)
    k0, k1, k5 = down(ol*(Gl+gl)/6), up(ou*(Gu+gu)/6), up(Gu**3/5)
    atom = up(ex(-a)[1]*A**3*V/F)
    p3 = up(min(A*L, B**3+3*B*C+atom
                - max(0, ol*(Gl+gl)-2*(B+Gl)/fl0**2)))
    low3 = down(max(0, b**3+3*b*c-ou*(Gu+gu)))
    pre = up(2*(ex(H)[1]-1)/(1-ex(-2*A)[1]))
    assert 0 <= low3 <= p3
    return H, Gu, Gl, gl, gu, ol, ou, b, B, c, C, L, ll, F, cap, sL, k0, k1, k5, atom, p3, low3, pre


def pbox(a, A, v, V, el, eu):
    (H, Gu, Gl, gl, gu, ol, ou, b, B, c, C, L, ll, F, cap, sL, k0,
     k1, k5, atom, p3, low3, pre) = init(a, A, v, V)
    assert cap < Q(".41")
    e = min(eu, cap)
    el = max(el, Q(1, 88), lo_sqrt(F*F/(F*F+1760**2)))
    if e < el:
        return
    assert e < Q(".41")
    d, f = ep(e)
    q = min(Q(1, 34), e, up(20*d/F))
    if q < Q(1, 88):
        return
    es, el2 = e*e, el*el
    M = Gl+a-min(B*e, Gu)
    M1 = Gu+A-b*el
    Vl = down(ol+el*(ll-b*b*es))
    Vu = up(ou+e*(L-B*B*el2))
    h = hi_sqrt(q/Vl)
    D = A*h
    l0 = hi_sqrt(1/(1-2*es))
    BU = up(1+es/(3*(1-es)))
    nu = up(pre*e/(1+e+pre*e))
    Y = up(e*L/(ol+e*(L-es*B*B)))
    X = down(ol/(ol+e*(L-es*B*B)))
    x2 = up(ou/(ou+el*(ll-el2*b*b)))
    X0 = down((1-d*d)/(1-el2*b*b/(b*b+C)))
    x1 = 1+2*q+(1+q)*(BU-1+es)*Y
    m3d = max(0, b-A*L*h*h*4/6)
    assert 4*L*h*h < 2
    x1n = 1+2*q+(1+q)*(min(BU-1, d**3/e*L*h*h)
              + es*(1-(1-L*h*h*2)*m3d*m3d/(B*B)))*Y
    x1b = 1+2*q+(1+q)*(l0-1+es)*Y
    x3 = q*e*Y*l0*l0
    E1 = es*sL
    d0, d1 = gu+E1, gl-E1
    J = (f**3+3*f**5)*L*sL
    ca = (e*atom+3*e**3*L*sL+J)/6
    pca = up(max(0, ca-el*low3*(1-PI1**2/20)/6))
    uu = 16*h*h
    m3 = max(0, b-p3*uu/6)
    pcb = e*p3/6
    if A*A*uu <= PI**2 and uu*L <= 2:
        pcb = max(0, pcb-el**3*m3*((1-d*d)*ll*(1-A*A*uu/12)/4+m3*m3/6))
    pcb = up(pcb)
    k3p = ((1+q)*pcb-max(0, k0-k5*min(PI1**2/a**2, h*h*16)))/Vl
    k3m = ((1+2*q)*k1+(1+q)*pca)/Vl
    pp0, pp3 = d0*h, max(0, k3p)*h
    pm0, pm3 = max(0, -d1)*h, k3m*h
    pn0 = max(0, A-b*el-d1)*h
    dt, du, dm = h*h*(k1+pca)/M, h*h*pcb/M, M1*h
    dxi = (1+((BU if uu*L <= 2 else l0)-1+es)*Y)*hi_sqrt(q*Vu)/M
    y0 = max(ONE, el/q, F*lo_sqrt(1-es)/20)
    row = (q, D, L*h*h, X, x2, X0, x1, x1b, x3, l0, pp0, pp3, pm0, pm3, pn0, nu,
           dt, du, dm, dxi, H*h, M*M/Vu, e, y0, -180*d/F, Vu/ol, A*A*q/ol, x1n)
    return tuple((down if j in NEGATIVE else up)(z) for j, z in enumerate(row))


def grid():
    groups = {}
    count = 0
    for i in range(43, 232):
        a, A = Q(i, 25), min(Q(i+1, 25), Q("9.25"))
        for j in range(4):
            for k in range(103):
                row = pbox(a, A, Q(j, 100), Q(j+1, 100), Q(k, 250), Q(k+1, 250))
                if row is None:
                    continue
                count += 1
                e = row[22]
                ig = sum(e >= Q(z, 100) for z in (5, 8, 12, 20, 28, 34, 38))
                jg = sum(A >= Q(z, 2) for z in (7, 9, 11, 13))
                grp = (ig, jg)
                if grp not in groups:
                    groups[grp] = list(row)
                else:
                    r = groups[grp]
                    for t, x in enumerate(row):
                        r[t] = (min if t in NEGATIVE else max)(r[t], x)
    print("primary boxes and groups", count, len(groups))
    return groups


def remainder(cut, q, D, X, x2, X0, l0, y0, Vo, At):
    k = Q(".975")
    total = Q(0)
    n = 16
    for i in range(n*cut, 23*n):
        l, t = Q(i, n), Q(i+1, n)
        if D*t <= PI:
            z = D*D*t*t
            f = max(Q(".4"), 1-z/12+z*z/360-z**3/20160)
        else:
            f = Q(".4")
        gam = down(X0*(1-q)*f/2)
        g = max(up((1+k*m*l*l/34)**-16)*expu(-gam*(1-m)*l*l) for m in (X, x2))
        if D*t > PI:
            g = max(g, up((1+k*X*l*l/34)**-16)*expu(-(1-q)*y0))
        total += g
    outer = 34/(30*k*X*23)*(1+k*X*23**2/34)**-15
    cross = Q(0)
    for c, u in ((Q(".95"), 3*PI/2), (Q(".63"), Q("12.5"))):
        w = down(c*u/hi_sqrt(At))
        cross += 34/(30*w*c)*(1+w*w/34)**-15
    return up(l0*(total/n+outer+hi_sqrt(Vo)*cross))


def primary(key, row):
    (q, D, Lh, X, x2, X0, x1, x1b, x3, l0, pp0, pp3, pm0, pm3, pn0, nu,
     dt, du, dm, dxi, c1, Qm, e, y0, earg, Vo, At, x1n) = row
    cut = 3 if key[0] <= 2 and key[1] >= 3 else 4
    assert cut*D < PI and cut*cut*dt < 1 and 4*Lh < 2
    assert 0 < X <= x2 <= 1 and X0 > 0 and 0 < c1*cut < 1
    slo = shi = dif = Q(0)
    for i in range(cut*N):
        l, x = Q(i, N), Q(i+1, N)
        z = x*x
        a0 = expl(-(x1n if x <= 2 else (x1 if Lh*z <= 2 else x1b))*z/2)
        cs = min(l0, expu(x3*z))
        kt = 1-c1*c1*z/12
        ks = X0*(1-D*D*z/12)
        assert ks > 0 and kt > 0
        gg = min(t*kt/(1+q*t*z/2)+(1-t)*ks for t in (X, x2))
        a1 = up(cs*expu(-gg*l*l/2))
        a2 = up(cs*expu(-gg*(1-q)*l*l/2))
        p0, p1, p2 = x*(pp0+pp3*z), x*(pm0+pm3*z), x*(pn0+pm3*z)
        assert p2 >= p1
        w = down((1-nu)*cos_lower(max(p0, p1))+nu*cos_lower(max(p0, p2)))
        lo = down(((1+w)*a0-(1-w)*a1)/2)
        t0, t1 = 1-dt*z, 1+du*z
        ws = min(ONE, p0) if p1 <= PI else ONE
        if p2 > PI:
            ws += nu*(1-ws)
        if dm*x*t1 > PI:
            ws = ONE
        if lo > 0:
            val = lo*l*l/2*t0*t0*max(0, 1-(dm*x*t1)**2/12)
        else:
            val = lo*z/2*t1*t1
        val -= a2*(dxi**2*z*z/8+dxi*x**3*t1*ws/2)
        dif += down(val)
        slo += lo
        shi += a1
    tail = remainder(cut, q, D, X, x2, X0, l0, y0, Vo, At)
    lo, hi, val = slo/N-tail, shi/N+tail, dif/N
    assert val > 0 and Q(".97")*lo > BETA
    E = expl(earg)
    adj = 2*E/(1-E)*(Q(".97")*lo-BETA)-2*tail
    margin = val*Qm-Q(".51")*hi+min(34*adj, 88*adj)
    print(*key, cut, fl(lo), ce(hi), fl(val), ce(tail), fl(margin))
    return lo, hi, val, margin


def primary_all(groups):
    print("e group, a group, cut; Z-, Z+, Delta0-, tail+, margin- (*10^6)")
    result = [primary(k, groups[k]) for k in sorted(groups)]
    lowest = min(row[-1] for row in result)
    assert lowest > Q(".07")
    print("minimum floor *10^6", fl(lowest))


def sbox(a, A, v, V, el, eu, r0, r1):
    (H, Gu, Gl, gl, gu, ol, ou, b, B, c, C, L, ll, F, cap, sL, k0,
     k1, k5, atom, p3, low3, pre) = init(a, A, v, V)
    el = max(el, Q(1, r1), lo_sqrt(F*F/(F*F+(20*r1)**2)))
    e = min(eu, cap, Q(".41"))
    if e < el:
        return
    d, _ = ep(e)
    q = min(Q(1, r0), e, up(20*d/F))
    if q < Q(1, r1):
        return
    V1 = up(ou+e*L)
    nu = up(pre*e/(1+e+pre*e))
    root = lo_sqrt(1-2*e*e)
    fac = up((1+2*nu*e/(1-e))/root*hi_sqrt(V1))
    alpha = up((2+4*q)/(F*lo_sqrt(1-e*e)))
    y0 = max(ONE, F*lo_sqrt(1-e*e)/20, el/q)
    y1 = e*r1
    top = up(2*(r1+2)/lo_sqrt(200))
    lq = hi_sqrt(L*q)
    hs = up(H*H*q/12)
    total = Q(0)
    for i in range(NS*18):
        l, w = Q(i, NS), Q(i+1, NS)
        k = max(Q(".4"), 1-hs*w*w)
        g = up((1+ol*k*l*l/34)**-16)
        co = down(cos_lower(w*lq))
        f = max(0, 1+min(co, co/root), (1-d*d)*(1+co))
        arg = min(top, (y0 if f >= alpha else y1)*(alpha-f))
        total += g*expu(arg)
    return up(fac*total/NS)


def secondary():
    count = 0
    worst = Q(0)
    rows = (34, 44, 58, 73, 88)
    for i in range(8, 47):
        a, A = max(Q(i, 5), Q("1.72")), min(Q(i+1, 5), Q("9.25"))
        for j in range(2):
            for k in range(9):
                for m, n in zip(rows, rows[1:]):
                    val = sbox(a, A, Q(j, 50), Q(j+1, 50), Q(k, 20), Q(k+1, 20), m, n)
                    if val is not None:
                        count += 1
                        worst = max(worst, val)
    o = geom(Q(".74"))[2]
    c = Q(".4")*o
    e = Q(".41")
    fac = (1+e)/(1-e)*hi_sqrt((1+e*Q("9.25")**2)/(1-2*e*e))
    tail = fac*expu(180/lo_sqrt(200))*34/(30*c*18)*(1+c*18**2/34)**-15
    print("secondary boxes, ceiling inside and outside *10^6", count, ce(worst), ce(tail))
    assert worst+tail < BETA


if __name__ == "__main__":
    common()
    small()
    groups = grid()
    primary_all(groups)
    secondary()
    print("all checks passed")
