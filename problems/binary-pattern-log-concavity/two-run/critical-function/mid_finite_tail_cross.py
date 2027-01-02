"""08-tail-phase.md。独立递推原点矩，并可选用 Arb 核查一阶根。"""
import sys

from fractions import Fraction as Q
from math import comb


def exact_moments():
    checks = 0
    for p in (2, 7, 10000, 381289):
        v = Q(1, p)
        single_mean = (1+v)/2
        single_second = (1+v)*(2+v)/6
        for weight in (Q(1, 7), Q(605), Q(10**20+1, 2)):
            # 独立递推整行耗时的一、二阶原点矩和质量。
            def shift(row, avg, second):
                a, b, c = row
                return a, b+a*avg, c+2*b*avg+a*second
            rows = [(Q(1), Q(0), Q(0))]
            rows.append(shift(rows[0], single_mean, single_second))
            for i in range(2, 51):
                one = shift(rows[-1], single_mean, single_second)
                two = shift(rows[-2], Q(1), Q(1))
                rows.append(tuple(x+weight*y for x, y in zip(one, two)))

            def derivatives(i):
                a, b, c = rows[i]
                u, w = b/a, c/a
                l = i+1
                # 直接对全部下降幂乘积求一、二阶系数。
                first = -sum(u+j*v for j in range(l))
                second = 2*sum(w+(j+k)*u*v+j*k*v**2
                               for j in range(l) for k in range(j))
                return first, second-first**2

            def singles(i):
                t = [comb(i-g, g)*weight**g for g in range(i//2+1)]
                assert sum(t) == rows[i][0]
                avg = sum(x*(i-2*g) for g, x in enumerate(t))/sum(t)
                variance = sum(x*(i-2*g-avg)**2 for g, x in enumerate(t))/sum(t)
                return avg, variance
            for m in (4, 6, 10, 16, 22, 32, 50):
                left, mid, right = [derivatives(i) for i in (m-2, m-1, m)]
                slope, curve = [(x-2*y+z) for x,y,z in zip(left, mid, right)]
                (mu_l, nu_l), (mu, nu), (mu_r, nu_r) = [singles(i) for i in (m-2, m-1, m)]
                j, ell = (mu_r-mu_l)/2, (nu_r-nu_l)/2
                e = weight**(m-1)/rows[m-1][0]**2
                T = mu*e/(1+e)
                ty = T*(mu/(1+e)-nu/(2*mu))
                assert mu_r+mu_l-2*mu == -2*T
                assert nu_r+nu_l-2*nu == 4*ty
                assert slope == -(p+1-m*T+j)*v
                assert curve == second_formula(m, v, mu, nu, j, ell, T, ty)
                checks += 1
    print("exact tiling moments and all three second differences", checks)


def second_formula(m, v, mu, nu, j, ell, T, ty):
    a = -2*m*(m-1)*T+2*(2*m-1)*j+2*(mu-T)
    b = 4*m*(m-1)*ty+2*(2*m-1)*ell+2*nu+4*ty
    c = 2*m*(-2*mu*T+T*T+j*j)+4*(mu-T)*j
    return ((1-v*v)/12-v*(1+v)/2)*a+v*v*(b-c)/4-(1+v)**2*(6*m-4)/4-m*v*v/2

def evaluate_root(p, m):
    from flint import arb as R
    v = R(1)/p

    def data(y):
        sigma = y/m
        x = sigma.tanh()
        e = (sigma.cosh()/y.sinh())**2
        mu = m*x/y.tanh()-x*x
        nu = x*(1-x*x)*(m/y.tanh()-2*x)-(m*x/y.sinh())**2
        T = mu*e/(1+e)
        ty = T*(mu/(1+e)-nu/(2*mu))

        def even(i):
            yy = i*sigma
            avg = i*x*yy.tanh()-x*x
            var = x*(1-x*x)*(i*yy.tanh()-2*x)+(i*x/yy.cosh())**2
            return avg, var
        ml, vl = even(m-1)
        mh, vh = even(m+1)
        j, ell = (mh-ml)/2, (vh-vl)/2
        sign = p+1-m*T+j
        return sign, mu, nu, j, ell, T, ty, m*(1-m*e)/(m+1)

    lo = R(1)/2**30
    hi = 2*m.log()+1
    assert data(lo)[0] < 0 and data(hi)[0] > 0
    for i in range(140):
        x = (lo+hi)/2
        d = data(x)[0]
        if d < 0:
            lo = x
        else:
            assert d > 0
            hi = x
    y = lo.union(hi)
    d, mu, nu, j, ell, T, ty, O = data(y)
    assert 0 in d
    value = second_formula(m, v, mu, nu, j, ell, T, ty)/m
    return y, T, value, O


def verify_roots():
    from flint import arb as R, ctx
    ctx.threads = 1
    ctx.prec = 256
    for p in (10000, 381289):
        for m in (2*((p+1)//2+1), 2*p, 2*p*p, 2**120, R(2)**(p*p//1000)):
            y, T, value, O = evaluate_root(p, R(m))
            assert value < -R(".10")*m*T
            print("within theorem", p, "log2(m)", (R(m).log()/R(2).log()).str(8),
                  "m curvature", value.str(12))
        star = R(p*p+3*p+5)/6+R(1)/(2*p+2)
        logm = 2*star+((p+1)/(4*star)).log()
        exponent = int((logm/R(2).log()).floor().unique_fmpz())
        for n in (exponent-1, exponent, exponent+1, exponent+2):
            m = R(2)**n
            y, T, value, O = evaluate_root(p, m)
            assert O > R(".90") and y > R(p*p)/900 and m.log() > R(p*p)/1000
            assert abs(value-(p+1)*(y-star)/(p*p)) < R("1e-20")
            assert value < 0 if n <= exponent else value > 0
            print("phase", p, "m=2^", n, "y-star", (y-star).str(12),
                  "m curvature", value.str(12), "O", O.str(12))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    exact_moments()
    if len(sys.argv) == 2:
        if sys.argv[1] != "--arb":
            sys.path.insert(0, sys.argv[1])
        verify_roots()
    elif len(sys.argv) != 1:
        raise RuntimeError("只传入包含 python-flint 的目录")
