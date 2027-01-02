"""Rational checks of the large-weight witnesses in 13-uniform.md."""
from fractions import Fraction as Q
from axis_bridge import exp_pair, invroot, SCALE

# 10^3 times the positive parameter t in exp(-t/p).
MILLI_T = (
    73040, 74484, 75328, 75926, 76390, 76769, 77090, 77367, 77612,
    77831, 78029, 78210, 78376, 78530, 78674, 78808, 78677, 79012,
    82973, 86942, 90852, 94769, 98691, 102619, 106552, 110488, 114428,
    118372, 122318, 126267, 130218, 134172, 138128, 142085, 146045, 150005,
    153968, 157932, 161897, 165863, 169830, 173798, 177768, 181738, 185709,
    189681, 193654, 197627, 201602, 205576, 209552, 213528, 217505, 221482,
)
EPS = Q(1, 1000)


def big_exp(t):
    lo, hi = exp_pair(Q(t)/16)
    return lo**16, hi**16


def bounds(P):
    if P <= 17:
        return Q(10**18), Q(10**18), Q(85, 4)
    low, high = big_exp(2*P+5+Q(12, P))
    return low, high, P+Q(16, 5)+Q(6, P)


def witness(t, p, level, weight):
    # Use the rational lower endpoint for z, and a single fixed p.
    v = t/p
    lo, hi = big_exp(t)
    elo, ehi = exp_pair(v)
    g_min, g_max = v/(ehi-1), v/(elo-1)
    r_min, r_max = t*t*lo/(hi-1)**2, t*t*hi/(lo-1)**2
    arg = 4*weight/p**2
    e_min = invroot(1+arg*r_max/g_min**2)
    e_max = invroot(1+arg*r_min/g_max**2)+Q(1, SCALE)
    assert 0 < e_min < e_max < 1
    b_min = t/2-(g_max+v)+t/(hi-1)
    omega = g_min*(g_min+v)
    assert b_min > 0 and omega > r_max
    numerator = g_max+v+t/2-b_min*e_min
    f = min(e*(1-e*e) for e in (e_min, e_max))
    denominator = omega+e_min*(omega-r_max)+b_min*b_min*f
    assert numerator > 0 and numerator**2 < (level-Q(1, 500))*denominator


def check(P, t):
    m_min, m_max, y = bounds(P)
    h = max(P+12, 32)
    assert 10**18 <= m_min <= m_max < 2*10**49 and h <= 66
    z = (P*m_min/(2*h))**2
    assert z >= 10**32 and Q(P, 2)/10**16 < Q(1, 10**12)
    assert h**3 < EPS*m_min**2
    # Upper bound for S and m E before the large-weight comparison.
    s = h-EPS
    assert 5*m_max*s < big_exp(2*s)[0]/1000
    assert 5*m_max < big_exp(2*s)[0]/10**5/2
    # At W, mu >= (1-10^-12) max(1,y_actual).
    ex = big_exp(y)[1]
    assert 4*m_min*(1-Q(1, 10**12))*y > (P+1+EPS)*(ex+1/ex)**2
    assert 5*10**10 < big_exp(2*y)[0]
    level = 1-(P+1+2*EPS)/(y-EPS)
    assert 0 < level < Q(99, 100)
    assert (1-Q(1, 10**17))*(1-(P+1+EPS)*(1+Q(1, 10**10))/(y-EPS)) > level
    p = 4*max(16, P)**2
    assert p >= P
    witness(t, p, level, z)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    assert len(MILLI_T) == 54
    for i, numerator in enumerate(MILLI_T, 1):
        check(i, Q(numerator, 1000))
    print("PASS P=1..54, 10^18 <= M(P) < 2*10^49, low-weight slope and long-word bounds")
    print("PASS 54 density witnesses, each below the high-weight comparison by more than 1/500")
