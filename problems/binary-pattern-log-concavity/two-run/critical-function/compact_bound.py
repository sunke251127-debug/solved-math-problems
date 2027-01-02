"""13-compact.md 的有理常数核验。只用标准库和 07 页的有理指数包围。"""

from fractions import Fraction as Q

from two_derivative_middle import exp_box, hi_sqrt, lo_sqrt

Z = 1187800
K = 10**18
PI = Q(22, 7)
GAP = 20 * (Z + 1)
T1, T2 = Q('2e-8'), Q('2.2e-10')


def upper(x):
    return exp_box(x)[1]


def lower(x):
    return exp_box(x)[0]


def density():
    assert 1 - Q('1e-6') * 100001 > Q('.89')
    assert Z * upper(54 * Q('1e-6') / Q('.89')**2) < 1188000
    assert 2 * Q('1e-6') * Q(3, 23) > Q('2.5e-7')
    assert (Q(449, 15125) - Q(57, 550)**2) / 4 > Q('.004')
    assert 26**2 * 4 * Z * Q(3, 23)**12 < Q('.08')
    assert Q('.004') / 4 > Q('2.5e-7')
    assert Z / hi_sqrt(Q(1, 4) + 4 * Z)**3 > Q('1e-4')
    print("density: M(H-1) > 2.5e-7 k")


def discs():
    r = Q('.004')
    s = Q('.005')
    assert upper(53 * r) * r < s
    assert (upper(52 * r) - 1 + 2*s + s*s) / (1-s)**2 < Q('.25')
    assert (1+s)**2 * (1 + Q('.25') / (1 + lo_sqrt(Q('.75')))) < Q('1.15')
    assert (1-s)**2 * lo_sqrt(Q('.75')) > Q('.85')
    assert (1+s) * Q('1.15')**2 / ((1-s)**2 * Q('.85')) < 2
    assert upper(106*r)/(1-s)**2 < Q('1.56')
    assert Q('1.56') * r < Q('.0063')
    assert 1 / lo_sqrt(Q('.75')) < Q('1.16')
    assert Q('1.25') / lo_sqrt(Q('.75'))**3 < Q('1.93')
    assert max(upper(r)/(1-s)**2,
               Q('1.16') * Q('1.56') + Q('1.93') * 11 * Q('.0063')**2,
               Q('1.93') * Q('1.1')) < 3
    assert 2 * Q('.85') * GAP > (1 + 2 * hi_sqrt(1 + 4*Z))**2
    assert Q('1.15') / Q('.85') < 2
    r = Q('.1')
    assert upper(r) < Q('1.106')
    assert r * upper(2*r) < Q('.123')
    assert (upper(2*r) - 1) / 4 < Q('.056')
    assert upper(2*r) / Q('.877')**2 < 2
    assert upper(r) / lo_sqrt(Q('.944'))**3 < 2
    assert upper(r + Q('.106')/lo_sqrt(3)) < Q('1.18')
    assert lower(-r) * lo_sqrt(Q('.944')) > Q('.87')
    assert upper(2*r) * Q('1.18')**2 / (Q('.877')**2 * Q('.87')) < 3
    print("complex discs: (r,C,A0) = (.004,3,2), (.1,2,3)")


def arcs():
    # p >= 2.  log(1+a) >= a/(1+a).
    a = 4 * T2 * (Q('.002')/PI)**2
    assert K * a / (2*(1+a)) > 170
    assert (K-1) > 170 * GAP
    # p = 1.  sin(|phi|/4) >= 2 sqrt(2) / pi * |phi|/4
    assert 1 / PI**2 > Q('.1')
    assert (K-1)*T1*Q('.025')**2 / (10 * hi_sqrt(4*Z+1)) > 170
    a = Q(4, 9) * (Q('.1')/PI)**2
    assert (K-1) * a / (2*(1+a)) > 170
    # outer error times M, N <= 3 sqrt(M)/y
    assert 20 * 3 * 200002 * 5 * 900**2 * 30 < 10**14 * lo_sqrt(K)
    assert 10**14 * K**3 < lower(17)**10
    print("outer arcs: error after normalization and multiplying by M < 1")


def moments():
    for r, c, A, m, M, E in [(Q('.004'), 3, 2, 30, 220000000, 10**8),
                               (Q('.1'), 2, 3, 4, 2000000, 130000)]:
        a = 2 * A / r
        b = c / (4*r)
        b2 = c / (6*r**2)
        eta = 1 + c*m*r/4
        assert eta*m*r/2 < 1
        # sum_{j>=2} 1/(2j)! <= (1/24)/(1-1/30).
        assert Q(1, 24)/(1-Q(1, 30)) < Q(1, 20)
        c0 = eta**4/10 + Q(c*c, 4)
        d1, d2 = c*m + c0*m*m*r/2, 2*b*m + c0*m*m
        local = hi_sqrt(2) * (14*a/r + 132*(b2+a*b) + 900*b*b
                              + 12*d2 + d1*(12*a+120*b))
        total = local + 16/r**2 + 1
        assert total < E
        assert 4 * Q(M-E, M+E) * (1 - Q(m*m, 4*M)) > 1
        assert Q('2.5e-7')*K > 4*(2*E+Q(m*m, 4))
        print("Gaussian: M >=", M, "error times M <", total//1 + 1, "<=", E)


def small_discs():
    # p = 1
    r = Q('.25')
    f = upper(r / lo_sqrt(3))
    assert r/lo_sqrt(3) + Q(1, 15) < 1
    assert f * (1+r*hi_sqrt(Z)*f) / ((1-r*r)**2 * lo_sqrt(1-r*r/4)) < 10**4
    # p = 2
    r = Q(1, 16)
    delta = 2*r+r*r
    assert delta / (lo_sqrt(5-delta)+lo_sqrt(5)) < Q('.03')
    assert (lo_sqrt(5)-1)/2 > Q('.6')
    assert (r+Q('.03')) / Q('1.2') < Q('.08')
    assert Q('.08')/Q('.92') + r/(1-r) < 1
    assert Q('1.08') * (1+r*Q('1.08')*(1+hi_sqrt(1+4*Z))/2) / (
        (1-r)**2 * lo_sqrt(1-delta/5)) < 10**4
    # p >= 3
    r = Q(1, 18)
    assert 4*Z * Q(1, 4400)**2 < Q(2, 3)
    delta = Q(2, 17) + Q(1, 17)**2 + Q(2, 3)
    assert delta < Q('.79') and lo_sqrt(1-delta) > Q('.45')
    assert (Q(1, 17) + delta/(1+lo_sqrt(1-delta))) / 2 < Q('.31')
    assert Q('.31') / Q('.69') + r/(1-r) < 1
    assert Q('1.31')*(1+r*Q('1.31')) / ((1-r)**2 * Q('.45')) < 6
    assert T2/(1-T2) < Q('1e-9') and 4*Z*T2 < Q('.0011')
    assert T2*(2 + hi_sqrt(1+4*Z)) < Q('1e-5')
    print("series at zero: normalized amplitudes and logarithms checked")


def small_moments():
    for t, alpha, D, ratio, bound in [
        (T1, Q(1, 2), 4, 8*hi_sqrt(Z), 10000),
        (T2, 2, 16, 16, 10000),
        (T2, Z+2, 6*(Z+2), 6, 6),
        (T2, 2, 4400, 2200, 6),
    ]:
        assert ratio <= 9000 and D*t <= Q('.0016')
        assert D*t*ratio <= Q('.01') and alpha*t < Q('.0003')
        assert bound*D*t <= Q('.0096')
    r = Q('.0016')
    # sum_{j>=2} j^n r^{j-2}, n=1,2,3
    for f, limit in [(1, Q('.021')), (1+r, Q('.041')), (1+4*r+r*r, Q('.081'))]:
        n = 1 if f == 1 else (2 if f == 1+r else 3)
        assert Q('.01') * (f/(1-r)**(n+1)-1)/r < limit
    assert (1+Q('.041'))/Q('.95') < Q('1.1')
    assert (1-Q('.041'))/Q('1.05') > Q('.9')
    assert Q('1.081') / (6*Q('.95')) < Q('.2')
    assert Q('1.021')*Q('.0003') < Q('.001')
    assert Q('.0096') / (1-r)**2 / (1-Q('.0096')/(1-r)) < Q('.011')
    assert 1 + Q('.011')*PI < Q('1.04')
    assert Q('1.04')*Q('.51') < Q('.54')
    print("small radii: bounds (6)-(8) checked")


def small_arc():
    assert (K-1) > 170 * GAP and 100*K*hi_sqrt(K) < Q('.001')*lower(17)**10
    assert 3/lo_sqrt(1000) < Q('.1')
    assert (Q('.2')*27+9)/lo_sqrt(1000) < Q('.46')
    assert Q('3.001')*Q('.1') < Q('.301')
    # cosh q - 1 <= q^2, |sinh q| <= 2|q|, |q| <= .003
    assert upper(Q('.003')) < 2
    real = (1-Q('.001')/2)**2 * (Q(1, 2)-Q('.301')**2/24)
    assert real - (Q('.55') * Q('.001') / 2)**2 > Q('.48')
    assert 2*Q('.55')*Q('.001') / 4 < Q('.001')
    assert (1+Q('.001')/2)**2 * upper(Q('.003')) / 2 < Q('.51')
    assert Q('.48') * (1-Q('.46')**2/2) - Q('.001') - Q('.0011')*Q('.51') > Q('.4')
    val = lower(Q('-.55')) + 7*lower(Q('-2.2')) + 19*lower(Q('-4.95'))
    assert Q('.8')*val/3 > Q('.39')
    assert Q('.9')*(Q(1, 2)-Q(1, 24)) > Q('.4')
    assert Q('1.08') * (3/Q('.8') + 1/(12*Q('.4')**2)) * upper(Q('-3.6')) < Q('.13')
    assert Q('.54')*2*PI**3/3 < 20
    assert 20*1000*hi_sqrt(1000) < Q('.001') * lower(40)**10
    assert Q('1.04') * hi_sqrt(PI/Q('.4')) < 3
    assert Q('.39') - Q('.13') - 2*Q('.001') > 4*Q('.05')
    print("full circle: Delta >= .05 gamma^2 / M_* when M_* >= 1000")


def edge():
    assert 1000*Q('1.03')/Q('.95') + 3 < 1200
    L = 9000*1200
    d = Q(L, K-1)
    assert (1+2*10**4*d)*upper(2*L*d) - 1 < Q('.00024')
    assert Q(K-1, GAP) - 2*L > 30
    assert 2*10**4 * upper(-30) < Q('1e-6')
    xi = Q('.00025')
    assert ((1+xi)/(1-xi) * Q(1200, 1201))**2 < 1-Q(1, K+1)
    print("edge: relative error < .00025, G > 1")


if __name__ == '__main__':
    assert __debug__
    density()
    discs()
    arcs()
    moments()
    small_discs()
    small_moments()
    small_arc()
    edge()
