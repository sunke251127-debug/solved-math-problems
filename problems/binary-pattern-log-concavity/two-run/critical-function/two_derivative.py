"""07-derivative.md 需要的有理常数，标准库，无浮点数。"""
from fractions import Fraction as Q
from math import factorial


def exp_bounds(x):
    term = Q(1)
    total = term
    for i in range(1, 33):
        term *= x/i
        total += term
    ratio = x/33
    assert 0 < ratio < 1
    return total, total + term*ratio/(1-ratio)


def phi_squared_upper(x):
    # 2(cosh x-1)/x^2
    terms = [2*x**(2*i)/factorial(2*i+2) for i in range(19)]
    ratio = x*x/(39*40)
    assert 0 < ratio < 1
    return sum(terms) + terms[-1]*ratio/(1-ratio)


def check_t():
    end = Q("4.04")
    assert 4*Q(125, 124) < end
    assert 1/(1+800/phi_squared_upper(end)) < Q(".065")**2
    assert Q(1, 2)-1/end+1/(exp_bounds(end)[0]-1) < Q(".272")
    assert Q(2, 12) <= Q(".18")
    for i in range(100, 202):
        a, b = Q(i, 50), Q(i+1, 50)
        assert 1-1/phi_squared_upper(b) < Q(".18")*a
    assert b == end
    assert exp_bounds(Q("2.4"))[0] > 11
    assert exp_bounds(Q(6))[0] > 401
    assert (exp_bounds(Q(3))[0]-1/exp_bounds(Q(3))[0])/2 > 10
    print("tilt OK: t<=4.04, e<.065, b/t<.272, c/t<.18")


def check_gamma():
    n = 123
    # 傅里叶绝对矩乘 n^(j/2)
    zeroth = Q("1.005")
    assert exp_bounds(Q(1, 6*n))[1]*n/(n-1) < zeroth**2
    second = zeroth*n/(n-2)
    fourth = 3*second*n/(n-4)
    assert second < Q("1.03") and fourth < Q("3.20")
    assert second*fourth < Q("1.82")**2
    peak = exp_bounds(Q(1, 246))[1]
    assert peak*second*Q(124, 123) < Q("1.04")
    assert peak**2*second*fourth*Q(124, 123)**3 < Q("1.86")**2
    print("kernel OK: k2=1.03, k3=1.82, k4=3.20, neighbors k2=1.04, k3=1.86")


def check_case(small):
    if small:
        e, m, T, U, d = map(Q, (".024", ".033", "1", "1.001", ".984"))
        assert (126*e+1)/124 < m
        assert Q(125**2, 125**2-1) < U
    else:
        e, m, T, U, d = map(Q, (".065", ".0666", ".032", ".093", ".957"))
        assert Q(126, 124)*e*Q("1.005") < m
        assert (1-e**2)*100-1 > 98
        assert 3*Q("1.005")/98 < T
        assert (3*Q("1.005"))**2/98 < U
    a, c, beta = Q("1.60"), Q(".18"), Q(".272")
    assert 1-Q("2.4")*beta*e >= d
    h = Q(".5")+beta*T
    assert Q("11.1")**2 < 124
    for t in (Q(0), Q("4.04")):
        x = c+2*beta**2*t
        positive = (d+d*d*t/4)*(1-a*x*t*m)
        assert positive > 0
        err1 = Q("1.82")*beta*x*t*U/Q("11.1")
        err2 = Q("1.03")*(x*m+h*h*t/124)
        err3 = (2*h**3*t*t/3+2*h*h*t)/124
        err4 = a*(h**4*t**3/6+2*h**3*t*t/3)/124
        dist = Q("1.04")*(c+x)+2*beta*c*t*Q("1.86")/Q("11.1")
        margin = positive-err1-err2-err3-err4-dist
        assert margin > Q(".05")
        print("small" if small else "large", "t", t, "margin floor *10^6", margin*10**6//1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    check_t()
    check_gamma()
    check_case(True)
    check_case(False)
