"""Exact bounds for the lattice comparison on 3r/4 <= u <= 3r+4."""
from fractions import Fraction as Q
from two_derivative import exp_bounds

S = 124
ROOT = Q("11.1")
T = Q("4.04")
H = T/10000
A = Q(".272")
C = Q(".18")
X = C+2*A*A*T
M = tuple(map(Q, ("1.03", "1.06", "1.08", "1.95", "3.50", "8.2", "19")))


def parameters():
    # Existence of the tilt; H/(1-exp(-H)) = 1 + H/2 + b(H).
    assert ROOT*ROOT < S and H < Q(".00041")
    assert Q(".35")*(Q(5, 2)+Q(4, S)+A) < 1-Q(1, S)
    assert T/4 > (1+Q(1, S))*(1+H/2+H*H/12)
    assert exp_bounds(T/2)[1] < Q("7.55")
    # phi(t) >= 1+t^2/24,  exp(H/2)*phi(H) <= exp(H)
    assert 1+Q(".35")**2/24 > exp_bounds(H)[1]
    assert Q(".35")**2/(12+Q(".35")**2) > H/2 + H*H/12
    # b(H) <= H^2/12 by the hyperbolic series.
    assert X < Q(".78")
    print("PASS tilt in (.35,4.04), marked-row coefficient < 7.55/p")


def moments():
    # Integral on |H w|<=.1, factor (1+.999 w^2)^(-s/2).
    assert ((1-Q(".05")**2/6)*(1-H*H))**2 > Q(".999")
    assert 2*(1-Q("1.571")**2/6) > 1
    assert Q(2, 1)/Q("3.142")*(1-H*H) > Q(".63")
    alpha = Q(".999")
    current = Q("1.02")
    assert current**2 > exp_bounds(Q(1, 6*S))[1]*S/((S-2)*alpha)
    assert current < M[0]
    for i in (2, 4, 6):
        previous = current
        current *= (i-1)*S/((S-1-i)*alpha)
        assert current < M[i] and current*previous < M[i-1]**2
    # Absolute discarded tails, scaled up for derivatives of order 0..3.
    assert exp_bounds(Q(1, 12*S))[1] < Q("1.01")
    assert 20*S**4*(10*H/Q(".63"))**(S-5) < Q(1, 10**60)
    assert (10*H/Q(".63"))*(1+Q(1,S))**4 < 1
    print("PASS Fourier moments, discarded tails < 1e-60 H/s^2")


def differences():
    pad = Q(".000001")
    frac = Q("1.02")
    # Difference of kernels, including derivatives; bounds multiplied by s^(i/2)/H.
    def err(i):
        return frac*(Q("1.01")*M[i+1]/ROOT+frac*H*M[i+2])+pad
    assert err(2) < Q(".20") and err(3) < Q(".36")
    # Bounds at the origin and for the simultaneous combinations.
    derivative = M[2]/2+frac*H**2*M[4]+frac*H*(Q("1.001")*M[4]+Q(".34")*M[6])
    assert derivative+pad < Q(".61")
    def mix(i):
        return Q(".5")*M[i+1]/ROOT+frac*H*M[i+2]
    diff = mix(2)+mix(1)/ROOT + Q("1.01")*Q(".51")*(M[2]+M[3]/ROOT)
    both = mix(2)+mix(0)+Q(".51")*(Q("2.01")*(M[2]+M[3]/ROOT)+M[1]/ROOT+M[2]/S)
    assert diff+pad < Q("1.1") and both+pad < 2
    assert Q("1.01")*M[2]+M[1]/ROOT+pad < Q("1.3")
    print("PASS second and third derivative errors < .20 H/s and .36 H/s^(3/2)")


def combine():
    u = Q("1.001")
    radius = Q(".5")+A
    # Compare the lattice kernels with the Gamma kernels, without the prefix.
    replace = Q(".20")*(C+X)*T+2*A*C*T*T*Q(".36")/ROOT
    linear = 2*A*T*(Q(".61")+Q(".18")*X*T*u/ROOT)+Q("1.1")*T
    quadratic = Q(".20")*(radius*T)**2
    assert replace + linear + quadratic + 2 < 12
    assert Q("1.04")+Q(".20")*H < Q("1.041")
    assert Q("1.86")+Q(".36")*H < Q("1.861")
    assert Q("1.82")+Q(".36")*H < Q("1.822")
    # One centered row change and a possible shift in the prefixed mixture.
    step = Q("1.041")*(C/2+X)+2*A*C*T*Q("1.861")/ROOT
    assert 3*radius+2*A*(1+2*u) < 4
    mark = (6*step + 4*radius*Q(".61")*H + 4*Q(".911")*X*T/ROOT
            + 2*radius*Q("1.3")+4*Q("1.041")*radius**2*T)
    assert mark < 22
    assert Q(".05")-(12+22*Q("7.55"))/10000 > Q(".032")
    print("PASS smooth kernel loss < 12 H/s, prefix loss < 22 t exp(t/2)/(sp), margin > .032 t/s")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parameters()
    moments()
    differences()
    combine()
