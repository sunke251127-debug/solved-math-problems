"""Rigorous central arcs and tails for chains-finite.md.

Use t = min(y, 1/y), with high=True on the reciprocal chart.
Every comparison is made with outward-rounded intervals or integers.
"""
from edges import require
from radical import system
from rigorous import Interval, ONE, S, ZERO


def exp_lower(u):
    x = ONE+u/4096
    for _ in range(12):
        x = (x*x).lower()
    return x


def cosine_loss(t):
    """Lower bound for 1 - cos(t) on [0, pi]."""
    p = t**2
    return (p*(ONE/2-p*(ONE/24-p*(ONE/720-p/40320)))).lower()


def coefficients(q, data, t, high):
    _, W, L, nums, amps, _ = data
    powers = [ONE]
    for _ in range(4*(3*q-2)+2):
        powers.append(powers[-1]*t)

    def poly(f, degree, remove=0, absolute=False):
        lo = hi = 0
        for i, c in f.items():
            if not c:
                continue
            index = (degree-i if high else i)-remove
            require(index >= 0, q, i, degree, high, remove)
            a = powers[index]
            x = abs(c) if absolute else c
            if x >= 0:
                lo += x*a.a
                hi += x*a.b
            else:
                lo += x*a.b
                hi += x*a.a
        return Interval(lo, hi)

    B = sum(powers[:q+1], ZERO)
    A = sum(powers[:q], ZERO)
    U = powers[q if high else q-2]
    w = (A**2+4*U).sqrt()
    rho, X = (powers[q], ONE) if high else (ONE, t)
    lam = rho+X*(A+w)/2

    def pair(f, d, r=0, ab=False):
        return poly(f.a, d, r, ab)+w*poly(f.b, d-(q-1), r, ab)

    def degree(j):
        return (3*q-2)*j-(q-1)

    # Cancel a common factor t in h or q-h, in v and in higher derivatives.
    dh = (pair(2*q*W*L-nums[1], degree(1), 1) if high else
          pair(nums[1], degree(1), 1))/(4*w*lam)
    h = q-t*dh if high else t*dh
    vv = pair(nums[2], degree(2), 1)/(16*w**3*lam**2)
    v = t*vv
    require(dh.a > 0 and vv.a > 0 and h.a >= 0 and h.b <= q*S, q, t, high)
    n3 = pair(nums[3], degree(3), 1, True)/(64*w**5*lam**3*vv)
    n4 = pair(nums[4], degree(4), 1, True)/(256*w**7*lam**4*vv)
    gamma = h*(1+h)**2/v.upper() if high else dh*(1+h)**2/vv
    bounds = []
    for j, (N, b, e) in enumerate(amps):
        d = q-1+b*q+e+int(j == 1)
        a0 = pair(N[0], d)/(2*w*(2*lam)**b)
        a1 = pair(N[1], d+3*q-2)/(4*w**3*(2*lam)**(b+1))
        a2 = pair(N[2], d+2*(3*q-2), 0, True)/(16*w**5*(2*lam)**(b+2))
        require(a0.a > 0, j, t, a0)
        bounds.append((a1/a0, (a2/a0).upper(), b))
    # Euler second derivatives of log A and log(w^2).
    A1 = sum((i*powers[i] for i in range(1, q)), ZERO)
    A2 = sum((i**2*powers[i] for i in range(1, q)), ZERO)
    var_a = A2/A-(A1/A)**2
    j = q if high else q-2
    var_p = (2*A1**2+2*A*A2+4*j*j*U)/w**2-((2*A*A1+4*j*U)/w**2)**2
    return (t, high, powers, B, A, U, w, rho, X, lam, dh, h, vv, v, n3, n4,
            gamma, bounds, var_a, var_p)


def minimum(*xs):
    return min(xs, key=lambda x: x.a).lower()


def outer_rate(q, t, high, powers, B, A, U, w, lam, vv, a):
    """Eigenvalue loss divided by v, starting from a loss t*loss in B."""
    large = a.a*100*q >= 315*S
    g = cosine_loss(a) if large else cosine_loss(314*ONE/(100*q))
    loss = ((g-2*powers[q]/(B**2))/((1-t)**2+2*g*t)).lower()
    if not large:
        total = ZERO
        for j in range(1, q+1):
            total += powers[j-1]*sum(powers[:2*(q-j)+1:2], ZERO)*cosine_loss(j*a)
        loss = minimum(loss, total/(B**2))
    loss = minimum(loss, ONE/4, A/(2*B))
    if loss.a <= 0:
        return ZERO
    d = A-(t if high else ONE)*B*loss
    wd = (d**2+4*U).sqrt()
    r = (1+(A+d)/(w+wd))/2
    return r*B*loss/(lam*vv)


def valid_arc(q, table, n, a, padding):
    (t, high, powers, B, A, U, w, _, _, lam, _, h, vv, v, n3, n4,
     gamma, amps, var_a, var_p) = table
    ws = ONE-var_p.upper()*a**2/2
    lc = ONE-v.upper()*a**2*(1+padding)/2
    if ws.a <= 0 or lc.a <= 0:
        return False
    wc = ws.sqrt()
    C = (n4/(wc**7*lc**4*12)).upper()
    D3 = (n3/(wc**5*lc**3*6)).upper()
    if (C*a*a).b >= padding.a:
        return False

    # Central contribution of the other branch, and the complementary arc.
    al = A*(1-a**2*var_a.upper()/2)
    if al.a <= 0 or al.a*al.a <= 4*U.b*S:
        return False
    den = al*(1+(1-4*U/al**2).sqrt())
    outer = outer_rate(q, t, high, powers, B, A, U, w, lam, vv, a)
    inner = ((A+w)/2-2*U/den)/(lam*vv)
    rate = minimum(outer, inner, ONE/(4*v.upper()))
    if wc.a*2 <= S or rate.a <= 0 or (rate*n).a < 2*S:
        return False
    inv = 1/(1-C*a**2)
    s = 1+h
    t0 = (v/(2*s)).upper()
    p2 = (D3*v/s).upper()
    rem = t0**2+2*p2+2*t0*p2*a+p2**2*a**2
    K = 1+(t0**2/2+p2)*a**2
    if (s**2*K**2*a**2).b >= 30*S or 4*n*S <= (s**2).b:
        return False
    R = (s**2*K**4/(12*(1-s**2*K**2*a**2/30))).upper()
    ca = cb = 0
    for m1, m2, b in amps:
        m2 = (m2/(wc**5*lc**(b+2))).upper()
        m = m1.absolute().upper()
        E = m**2/2+m2
        F = rem+2*t0*m+m*rem*a+m2*K**2+(1+E*a**2)*R
        H = (m1+v/s).absolute().upper()+F*a
        c1 = 15*C/2+inv**2*inv.sqrt()*(3*F+105*D3**2*inv**2/2+15*H*D3*inv)
        c2 = inv*inv.sqrt()*(3*C*inv/2+E)
        ca, cb = max(ca, c1.b), max(cb, c2.b)
    ca, cb = Interval(ca, ca), Interval(cb, cb)
    tail = 30*(n*ONE).sqrt()/exp_lower(rate*n)
    jtail = 4*n*tail+3/exp_lower(a*a*n/4)
    lower = gamma*(1-ca/n-jtail)/(1+cb/n+tail)*(1-s**2/(4*n))
    return lower.a > S


def verify(q, low=304, high=192, mid=256):
    data = system(q)

    def box(i, d, reverse):
        t = Interval(i*S//d, (i+1)*S//d)
        try:
            table = coefficients(q, data, t, reverse)
            dh, h, vv, v = table[10:14]
            if h.b*16 <= S:
                return 1
            lower_k = low*(v/h) if reverse else low*(vv/dh)
            lower_d = high*(vv/dh) if reverse else high*(v/(q-h))
            n = max(mid*v.a, lower_k.a, lower_d.a)//S
            for radius in (40, 32, 45, 27, 37, 23, 20, 17, 14, 12, 10, 8):
                for padding in (16, 30):
                    if valid_arc(q, table, n, radius*ONE/100, padding*ONE/100):
                        return 1
        except ArithmeticError:
            # An inconclusive interval must be subdivided, never skipped.
            if d >= 8192:
                raise
        require(d < 8192, q, i, d, reverse)
        return box(2*i, 2*d, reverse)+box(2*i+1, 2*d, reverse)

    count = sum(box(i, 32, reverse) for reverse in (False, True) for i in range(32))
    print(f"q={q}: {count:,} rational intervals cover both central charts.", flush=True)
    return count


if __name__ == "__main__":
    for q in range(4, 9):
        verify(q)
