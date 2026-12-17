"""Certified bulk inequalities for triple counts, using integer intervals."""

from radical import P, NUMS, AMPS, W, L, D
from rigorous import S, ONE, Interval
from edges import LIMIT, require


def getpowers(t, n):
    a = [ONE]
    for _ in range(n):
        a.append(t*a[-1])
    return a


def prep(i, n):
    # y = p/q. Homogenize the radical and remove the vanishing factors
    # of h and v before evaluating, including on the end intervals.
    p = Interval(i*S//n, -(-(i+1)*S//n))
    q = 1-p
    pp, qq = getpowers(p, 28), getpowers(q, 28)

    def poly(f, degree, i0=0, unsigned=False):
        require(not f or i0 <= min(f) <= max(f) <= degree <= 28, degree, i0, f)
        return sum((abs(a) if unsigned else a)*pp[j-i0]*qq[degree-j]
                   for j, a in f.items())

    u = 1-p*q
    w = (u**2+4*p*q**3).sqrt()
    lam = q**3+p*(u+w)/2
    G = 1-2*p*q

    def pair(f, degree, i0=0, unsigned=False):
        return poly(f.a, degree, i0, unsigned)+w*poly(f.b, degree-2, i0, unsigned)

    hp = pair(NUMS[1],5,1)/(4*w*lam)
    hq = pair(6*W*L-NUMS[1],4)/(4*w*lam)
    h = hp*p if 2*i<n else 3-hq*q
    v0 = pair(NUMS[2],11,1)/(16*w**3*lam**2)
    v = v0*p*q
    require(hp.a > 0 and hq.a > 0 and v0.a > 0 and 0 <= h.a <= h.b <= 3*S, i)
    if 2*i < n:
        gamma = hp*(1+h)**2/(v0*q)
        bound = (v0*q/hp).lower()
    else:
        gamma = h*(1+h)**2/v.upper()
        bound = (v0*p/hq).lower()
    loss = 3*ONE/25+21*p*q/(50*G**2)
    b = u-q*G*loss
    rho = (1+b/(b*b+4*p*q**3).sqrt())/2
    outer = rho*G*loss/(lam*v0)
    inner = ((u+w)/2-5*p*q**3/2)/(lam*v0)
    # Vw is the variance of the exponent in P at y. It controls the
    # modulus of W on the central arc. lc is the bootstrap threshold.
    Vw = poly(D(D(P)),4)/w**2 - (poly(D(P),4)/w**2)**2
    wc = w*(1-Vw.upper()/8).sqrt()
    lc = lam*(1-3*v.upper()/16)

    require(wc.a > 0 and lc.a > 0 and b.a > 0, i, wc, lc, b)

    def logj(j):
        return (pair(NUMS[j],7*j-3,1,True)/(4**j*wc**(2*j-1)*lc**j*v0)).upper()
    C, D3 = logj(4)/12, logj(3)/6
    amps = []
    for j,(nums, b, e) in enumerate(AMPS):
        r = 2+3*b+e+int(j == 1)
        a0 = pair(nums[0],r)/(2*w*(2*lam)**b)
        a1 = pair(nums[1],r+7)/(4*w**3*(2*lam)**(b+1))
        a2 = pair(nums[2],r+14,0,True)/(16*wc**5*(2*lc)**(b+2))
        require(a0.a > 0, i, j, a0)
        amps.append((a1/a0, (a2/a0).upper()))
    return v, h, gamma, bound, outer, inner, C, D3, amps


def prepare(i, n):
    v, h, gamma, bound, outer, inner, C, D3, amps = prep(i, n)
    require(0 <= C.a <= C.b < 2*S and 0 <= D3.a, i, C, D3)
    require(4*v.b < 5*S and min(outer.a, inner.a)*25 >= 2*S, i, v, outer, inner)
    # a=1-C/4, bound the trigonometric remainder
    inv = 1/(1-C/4)
    s = 1+h
    t = (v/(2*s)).upper()
    p2 = (D3*v/s).upper()
    rem = t*t+2*p2+t*p2+p2**2/4
    Kc = 1+t*t/8+p2/4
    require((s.upper()**2*Kc**2).b < 120*S, i, s, Kc)
    R = s.upper()**2*Kc**4/(12*(1-s.upper()**2*Kc**2/120))
    coeffs = []
    for m1, m2 in amps:
        E = (m1**2/2).upper()+m2
        M = m1.absolute().upper()
        F = (rem+2*t*M+M*rem/2+m2*Kc**2+(1+E/4)*R).upper()
        H = ((m1+v/s).absolute()+F/2).upper()
        ca = (15*C/2+inv**2*inv.sqrt()*(3*F+105*D3**2*inv**2/2+15*H*D3*inv)).upper()
        cb = (inv*inv.sqrt()*(3*C*inv/2+E)).upper()
        coeffs.append((ca, cb))
    return h, gamma, bound, coeffs


def tail_checks():
    # Sum of the first 81 positive terms is a rational lower bound on exp.
    def exponential(t):
        term = ONE
        total = ONE
        for k in range(1, 81):
            term = term*t/k
            total += term
        return total.lower()

    for t in (184, 240):
        root = (t*ONE).sqrt()
        decay = exponential(2*t*ONE/25)
        outside = 120*t*root/decay + 3/exponential(t*ONE/16)
        require((30*t*root/decay).b < S, t, "I")
        require((outside*(6 if t == 184 else t)).b < S, t, "J")


def certify(i, n):
    h, gamma, bound, coeffs = prepare(i, n)
    t = bound.a*LIMIT//S
    require(t >= 184, t)
    loss = ONE/6 if t < 240 else ONE/t
    scores = []
    for j, (a, b) in enumerate(coeffs):
        require(a.a > 0 and b.a > 0 and (a/t+loss).b < S, i, j, a, b)
        lower = gamma*(1-a/t-loss)/(1+(b+1)/t)*(1-(1+h)**2/(4*t))
        # Even the original scale k+1 suffices.
        require(100*lower.a > S*(96 if j != 3 else 93), i, j, lower)
        # The box meets y >= 0.085 iff (i+1)/n >= 17/217.
        if (i+1)*217 >= n*17:
            require(10000*lower.a > 9919*S, i, j, lower)
        scores.append(lower.a)
    return scores


if __name__ == "__main__":
    tail_checks()
    n = 4096
    results = [certify(i, n) for i in range(n)]
    print("Bulk:", n, "intervals. Lower bounds rounded down in millionths:",
          [min(x)*10**6//S for x in zip(*results)])
