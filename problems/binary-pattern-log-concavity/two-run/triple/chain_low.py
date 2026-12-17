"""Effective lower-edge bound for all caps q>=4 at z=1 (chains-finite.md)."""

from fractions import Fraction as F
from edges import require


ORDER = 40
N = ORDER+1
ONE = [1]+[0]*ORDER


def multiply(a, b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(N)]


def minus(a, b):
    return [x-y for x, y in zip(a, b, strict=True)]


def plus(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def shift(a, j):
    return ([0]*j+a)[:N]


def divide(a, b):
    out = []
    for i in range(N):
        c = a[i]-sum(b[j]*out[i-j] for j in range(1, i+1))
        out.append(c if b[0] == 1 else F(c, b[0]))
    return out


def euler(a):
    return [i*x for i, x in enumerate(a)]


def logs(q):
    # Series in y. H = P + y^(q-2)/H up to y^ORDER.
    p = [int(i < q) for i in range(N)]
    h = p
    for _ in range(ORDER//(q-2)):
        h = plus(p, shift(divide(ONE, h), q-2))
    require(h == plus(p, shift(divide(ONE, h), q-2)))
    w = minus(plus(h, h), p)
    lam = plus(ONE, shift(h, 1))
    slope = divide(euler(lam), lam)
    slope1 = plus(ONE, slope)
    a3 = divide(h, w)
    a4 = divide(lam, w)
    a2 = plus(a3, a4)
    a1 = plus(multiply(a3, plus(ONE, divide(minus(p, shift(ONE, q-1)), lam))),
              shift(divide(ONE, w), q-2))
    amp = [divide(divide(a, slope1), lam if j <= 1 else ONE)
           for j, a in enumerate((a1, a2, a3, a4))]
    # [t^(n-1)] d/dt F(y(t)) = [y^n] (D F) / lambda^n.
    derivs = [slope]+[divide(euler(a), a) for a in amp]
    power = ONE
    result = [[] for _ in derivs]
    for n in range(1, N):
        power = divide(power, lam)
        for row, d in zip(result, derivs):
            row.append(sum(d[j]*power[n-j] for j in range(n+1)))
    return result


def verify():
    eta, r, radius = F(1, 16), F(9, 10), F(7, 50)
    x = eta/r
    # Tail for i >= ORDER, both value and derivative bounds.
    ratio = x/radius
    first = (ORDER+1)*ratio**ORDER/(3*radius)
    tail_ratio = ratio*F(ORDER+2, ORDER)
    require(tail_ratio < 1)
    value_tail = first/(1-tail_ratio)
    deriv_tail = first*ORDER*(1/eta+2/r)/(1-tail_ratio)
    for q in range(4, N+3):
        a, *amps = logs(q)
        require(a[:2] == [1, -1], q)
        for j, b in enumerate(amps):
            require(-2 <= b[0] <= -1 and abs(b[1]) <= 3, q, j)
            loss = value_tail
            positive = negative = deriv_tail
            for i in range(1, ORDER):
                drift = abs(b[i])*F(1, 1000)
                pos = max(0, a[i]+drift)*x**i
                neg = max(0, -a[i]+drift)*x**i
                loss += neg
                positive += pos*i*(1/eta+2/r)
                negative += neg*i*(1/eta+2/r)
            require(loss < F(9, 100) and positive < F(89, 100) and negative < 2,
                    q, j, loss, positive, negative)
    require(15*F(3, 5)**63*16*65 < F(1, 10**8))
    print("All caps q>=4: effective lower-edge estimates on s>=64, n>=16(s+1).")


if __name__ == "__main__":
    verify()
