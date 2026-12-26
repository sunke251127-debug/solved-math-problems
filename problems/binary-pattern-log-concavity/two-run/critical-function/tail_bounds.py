"""Rational verification of constants and all four tail losses for r>=240."""
from fractions import Fraction as Q
from math import factorial

def expneg(x):
    """Strict upper bound by reciprocating the first 121 positive Taylor terms."""
    x=Q(x)
    return 1/sum(x**k/factorial(k) for k in range(121))
def sqrt_upper(x,k=10000000):
    from math import isqrt
    return Q(isqrt(int(x*k*k))+1,k)
def atan(x):
    s=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(16))
    return s,s+x**33/33


def far_field(z):
    t=48
    Y=expneg(t)/(1-expneg(t))**2
    assert max(4*z,1)*t*t*Y < Q(1,10**12)
    for i in range(5):
        assert 4*z*t**(i+2)*Y/factorial(i)<Q(1,10**8)
        assert t**i*Y/factorial(i)<Q(1,10**8)
    assert 2*z*t**2*Y< Q(1,10**12)
    assert t*Y+z*t**3*Y < Q(1,10**6)
    assert t*t*Y*(1+2*z)+z*t**4*Y < Q(1,10**6)


def fine_lattice():
    H=Q(53,100000)
    omega=1-H**2
    assert Q(200,381288)<H
    c0=Q(99998,100000)
    assert omega*(1-(5*H)**2/6)**2>c0
    assert 4*omega/Q(22,7)**2>Q(2,5)
    drift=H/((1-H/2)*(1-expneg(Q(2,5))))
    assert drift<Q(2,1000)
    assert (Q(91,100)+drift/Q(34,100))/(1-drift/Q(34,100))<Q(93,100)
    assert Q(93,100)*Q(91,100)**(240-1)<Q(911,1000)**240
    return H, omega, c0


def medium_lattice():
    H=Q(77,1000)
    omega=1-H**2/12
    assert Q(200,2623)<H
    c0=Q(997,1000)
    assert omega*(1-H**2/6)**2>c0
    assert 4*omega/Q(22,7)**2>Q(2,5)
    drift=Q(201,2623)/(1-H/2)
    assert drift<Q(8,100)
    assert (Q(915,1000)+drift/Q(34,100))/(1-drift/Q(34,100))<Q(16,10)
    assert Q(16,10)*Q(915,1000)**(240-1)<Q(918,1000)**240
    return H, omega, c0


def tails(z, *, lattice=False, medium=False, wider=False):
    """All constants are rational. Each driver selects one published regime."""
    if not __debug__:
        raise SystemExit("use assertions")
    a = Q(3,10)
    if medium:
        assert lattice and not wider
        H, omega, c0 = medium_lattice()
        decay, correction, variance = Q(290,1000), Q(65,100), Q(164,100)
    else:
        H, omega, c0 = fine_lattice() if lattice else (Q(0), Q(1), Q(1))
        decay = Q(294 if wider else 297, 1000)
        correction = Q(654 if wider else 660, 1000)
        variance = Q(165,100)
    b=Q(23,5)
    r=240
    assert b*b<r*a*a
    assert Q(12533,10000)**2 < (16*atan(Q(1,5))[0]-4*atan(Q(1,239))[1])/2
    assert Q(12534,10000)**2 > (16*atan(Q(1,5))[1]-4*atan(Q(1,239))[0])/2
    assert Q(1,4)-2*Q(119,1000)-Q(119,1000)/r>0
    assert Q(1,4)-2*Q(609,1000)-Q(609,1000)/r+Q(r,r+1)>0
    assert c0/(2+c0*a*a)+decay > Q(76,100)
    assert c0/(2+c0*a*a) > Q(47,100)
    t = 10
    e = expneg(t)
    assert 0 < e < 1
    Y = Q(e, (1-e)**2)
    assert t*t*Y < Q(5,1000)
    limit = Q(133 if wider or medium else 128,100)
    step = Q(10, 2*2623) if medium else H/2
    assert 0 <= step < 1 and 4*z*t*t*Y < limit*(1-step)**2
    assert correction**2 * (1+limit) < 1
    assert correction*Q(45,100) >= decay
    if wider:
        assert correction*Q(45,100) > decay
    assert omega+correction*(omega-Q(5,1000)) > variance
    assert 2*(1+H) + z*t**3*Y/(1-H/2)**2 < 6
    assert (c0-Q(5,1000))/(2*(1+a*a)) > Q(45,100)
    assert 15*(1+Q(1,2*r)) < Q(1504,100)
    radius = 2 if medium else 10
    if lattice:
        assert (1+Q(5,1000)*radius**2)/(1+Q(2,5)*radius**2) < (1-Q(45,100)*a**2)**2
    else:
        far_field(z)

    def gaussian(p, A, B):
        exp = expneg(p*b*b)
        j = Q(exp, 2*b*p)
        return A*j + B*(b*exp+j)/(2*p)

    for fast in (False, True):
        p = Q(76 if fast else 47,100)
        assert Q(12534,10000)**2 < 2*p*Q(13,10)**2
        base = Q(918 if medium else 911, 1000)
        e1 = 3*r*(1+Q(101,100)*(1+sqrt_upper(Q(100,12)))/2)*base**r*Q(13,10)
        e2 = 3*gaussian(p, Q(1,2), Q(1504,100))
        arc = Q(sqrt_upper((1+c0*a*a)**(3-r),10**15), a*c0)
        if lattice:
            # Past the local arc use the common global sine bound.
            arc += sqrt_upper((1+Q(2,5)*radius**2)**(3-r),10**50)*Q(5,2*radius)
        e3 = 2*(2*r+Q(1,2))*sqrt_upper(Q(r))*arc/(r-3)
        if fast:
            e3 *= expneg(decay*a*a*(r-1-int(lattice)))
        e4 = gaussian(variance/2 if fast else c0/2, Q(1,2), Q(187,10) if lattice else 18)
        values = e1, e2, e3, e4
        if medium:
            bounds = [5,15,18,3] if fast else [5,11140,8500,2500]
        elif lattice:
            bounds = [1,15,15,3] if fast else [1,11140,7750,2350]
        else:
            bounds = [1,15,15 if wider else 13,2] if fast else [1,11140,7690,2210]
        if lattice:
            print("actual upper bounds in micro-units", [int(x*10**6)+1 for x in values])
        assert all(x < Q(y,10**6) for x,y in zip(values,bounds))
        assert sum(bounds) < ((60 if medium else 50) if fast else 25000)
        print("t>=10" if fast else "t<10", "micro-units", bounds, sum(bounds))
    print("PASS all constants")
