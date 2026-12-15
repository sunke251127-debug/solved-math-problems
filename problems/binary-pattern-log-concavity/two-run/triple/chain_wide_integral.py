"""Fourier integral inequalities for chains-uniform.md."""

from chain_bulk import exp_lower
from chain_wide_derivatives import bigger, maximum, minimum, smaller
from chain_wide_edges import LOW
from chain_wide_moments import positive
from edges import require
from rigorous import ONE, S, ZERO


def tails(data, a):
    (_, _, z, t, tq, _, g, B, _, _, _, V, M, _, _, r, _, d,
     _, _, _, lam, _, L, R, T, _, _) = data
    W = (M+3*V**2)/12
    slope = (1+1/(1+16*r).sqrt())/(2*lam)
    rate = 19*d/(20*R)
    require((rate*T).a >= 2*S, "inner decay")
    total = 3*a/exp_lower(rate*(T-2*R))
    points = [a, a+ONE/25, a+ONE/10, a+9*ONE/50, a+3*ONE/10,
              a+ONE/2, 33*ONE/25, 8*ONE/5]

    def quartic(x):
        return x**2*(V-W*x**2)

    for i, x in enumerate(points):
        last = i == len(points)-1
        y = x/L
        # Divide the cosine and geometric bounds by zeta^2.
        G = positive(y**2*(1-(z*y)**2/12))
        loss = (t*(G-4*tq/B**2)/(g**2+t*G)).lower()
        if not last:
            nxt = points[i+1]
            require(nxt.a > x.b)
            loss = maximum(loss, minimum(quartic(x), quartic(nxt)))
        require(0 < loss.a <= S, "insufficient decay", x)
        eps = minimum(1-(1-loss).sqrt(), d/2)*slope
        rate = (eps+eps**2/2)/R
        require((rate*T).a >= 2*S, "outer decay", x)
        if last:
            # 16*pi < 51. The Parseval estimate saves one factor 1/B.
            total += 51*L/B/exp_lower(rate*(T-4*R))
        else:
            total += 3*(nxt-x)/exp_lower(rate*(T-2*R))
    return (4*(T*ONE).sqrt()*total/5).upper()


# Absolute moments of a standard Gaussian, using sqrt(2/pi) < 4/5.
MOM = [ONE, 4*ONE/5]
for i in range(2, 26):
    MOM.append((i-1)*MOM[i-2])


def moments(T, C, a):
    """Upper bounds for Gaussian moments with a quartic perturbation."""
    b = 1/positive(1-C*a**2)
    rt = b.sqrt()
    f = C/(2*T)
    ans = {}
    # Stop the exponential at any order from zero to three. In each
    # case integrate the last term against exp(-(1-C*a^2)*x^2/2).
    for j in (2, 4, 5, 6, 8):
        scale = b**((j+1)//2)*(rt if j % 2 == 0 else ONE)
        power = ONE
        total = ZERO
        v = MOM[j]*scale
        for i in range(1, 4):
            total += MOM[j+4*i-4]*power
            power = power*f/i
            scale *= b**2
            v = smaller(v, total+MOM[j+4*i]*power*scale)
        ans[j] = v
    return ans


def sufficient(R, T, inv, gamma, C, Cd, F, A, H, a, tail):
    """Test both ranges of (1+h)^2/(2mv). Here gamma means 1/Gamma."""
    C = bigger(C, ZERO)
    R, gamma = R.upper(), gamma.upper()
    U = inv.upper()
    require(T >= 20 and (a**2*T).a >= S and inv.a >= 0 and C.a >= 0)
    E = H+A**2/2
    dr = (1+Cd*a**2)/2
    d = (dr**2+(F*a)**2).sqrt()
    kc = 1/positive(1-(d*R*a**2)**2/2)
    p = moments(T, C, a)
    up = 1+(C*p[4]/2+E*p[2])/T+tail
    x = a*(T*ONE).sqrt()
    ga = 4*(x+1/x)/5/exp_lower(a**2*T/2)
    D = (15*Cd/2+H*p[4]+F**2*p[8]/2+A*F*p[6])/T
    J = (2*R*U*kc/T)*(dr*(A*p[4]+H*p[5]/(T*ONE).sqrt()+F*p[6])
                      + F*(p[4]+E*p[6]/T))
    V = kc*d**2*(R*U)**2*(p[4]+E*p[6]/T)/T
    cut = 9*ONE/20
    large = (2*T*inv.lower()**2*cut).a < S
    u = cut if large else 1/(2*T*inv.lower()**2)
    lower = (1-u/2-ga-D-J-V-4*T*tail*U**2)/up
    small_ok = (lower*(1-u/2)-gamma).a > 0
    if not small_ok or not large:
        return small_ok
    # 1-exp(-9/20) > 9/25.
    dl = 2*(3*Cd/2+H*p[2]+F**2*p[6]/2+A*F*p[4])/T
    jl = kc*d*R*(p[2]+E*p[4]/T)/T
    vl = kc*d**2*R**2*(p[4]+E*p[6]/T)/(2*T*T)
    v = (9*ONE/25-2*ga-dl-jl-vl-2*tail)/up
    return ((LOW+1)*v).a > S
