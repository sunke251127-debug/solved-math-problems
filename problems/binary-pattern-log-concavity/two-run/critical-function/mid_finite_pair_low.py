"""09-pair.md 的整数、有理数与指数包围。"""
from fractions import Fraction as Q
from two_derivative_middle import exp_box


def left(p, k, q, coarse):
    # 已将 X+2 增至 1.2*(p-2)+2。L=s+q-2 用下界 k+q-2。
    L = k+q-2
    if coarse:
        return Q(".99")*(1+L/(Q("1.7")*p))**(p-4)*(Q("2.2")/(L+4))**4
    return (Q(".99")*(1+L/(Q("1.7")*p-Q("1.9")))**(p-4)
            * ((1+Q("2.2")*(p-2)/(L+4))/p)**4)


def main():
    k, p = Q(34), Q(25)
    assert 36*(1+2/(k-1)) < 60
    assert 56*(1+2/(k-1)) < 60
    assert exp_box(3*p/(p-2))[1] < 27
    assert 2*exp_box(2*p/(p-2))[1] < 27
    z = Q("3.58")
    assert 4*(k+1)/(k+5) > z and 1/z+1/p < Q(".5")
    ratio = p*(exp_box(z/p)[1]-1)/(exp_box(z/2)[0]-exp_box(-z/2)[1])
    assert 4*ratio**2 < Q("1.75")
    print("direct, (1,-1), (0,-1): 60, 27 and 1.75")

    # D>=4, (-1,1)。
    c = Q("2.04")
    ell = p-2
    assert (2*k-1)/(k-1) < c
    assert ((1-Q(".4")*(c-1))*4-1)*ell-1-2*c > (c-1)*(ell-2)
    assert Q(".7")+1/p <= Q(".74")
    den = ((1-1/p)*(1-2/p)*(1-3/p)*
           (1+(1-2/ell)*(k-1)/(5*(k/5+1))))
    assert den > Q("1.35")
    assert (2*(k+2)/k)**2*(1+Q(".74")*24/Q("1.35")) < 64
    print("(-1,1): 64")

    # D=1..3，US^3。平移后的上限损失、增长率、单调性。
    assert (1+(k+3)/(Q("2.2")*p))**(-25)*4 < Q(".01")
    assert 25*4 > Q("2.2")*p+k+4
    assert 4*Q("2.2")*(p-2) < (k-1)*(p-4)
    assert 21*(k-1) > 4*(Q("1.7")*p+k-1)
    assert 21*(k+2) > 5*(Q("1.7")*p+2*k-1)
    for bound in range(25, 36):
        coarse = bound == 35
        vals = []
        for q in range(1, 36):
            den = left(bound, k, q, coarse)
            for d in (1, 2, 3):
                i = max(Q(d), (k-1-q)/2)
                b = q*(q+1)*(q+2)*(k+2)/(i*(i+q)*(i+q+1)*(q+2*d))
                vals.append(b*(Q("1.4")*d)**2/den)
        # q>=35，令 k=q-1，并用 b<=(k+2)/d。
        vals.append(3*Q("1.4")**2*(k+2)/left(bound, k, 35, coarse))
        worst = max(vals)
        assert worst < Q(".12")
        print("(-1,0)", bound, "or larger" if coarse else "", "ceiling *10^6",
              -(-worst*10**6//1))

    assert (k+2)**2/(400*k*k) < Q(".003")
    assert 4*Q(".997")**2*k*k/((k+1)*(k+3)) > Q("3.54")
    assert (60+27+64)/Q(100)+Q("1.75")+Q(".12") < Q("3.54")
    print("151 + 1.87 lambda/k^2, p>=25, k>=34, u<=3r/4 OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    main()
