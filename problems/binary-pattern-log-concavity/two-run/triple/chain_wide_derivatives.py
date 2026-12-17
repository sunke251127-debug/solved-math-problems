"""Tilt and analytic derivative bounds for chains-uniform.md.

All geometric data have been scaled by zeta. No divergent power of q is
needed on either chart. Coefficients in a jet are upper bounds for the
absolute derivatives divided by their factorials.
"""

from chain_wide_edges import LOW, HIGH
from chain_wide_moments import (cap, fourth_geom, intersection, join,
                                positive)
from edges import require
from rigorous import Interval, ONE, S, ZERO


def smaller(*args):
    return min(args, key=lambda x: x.b).upper()


def bigger(*args):
    return max(args, key=lambda x: x.b).upper()


def minimum(*args):
    return min(args, key=lambda x: x.a).lower()


def maximum(*args):
    return max(args, key=lambda x: x.a).lower()


def add(x, y):
    return [a+b for a, b in zip(x, y)]


def scale(x, a):
    return [b*a for b in x]


def product(x, y):
    return [sum((x[i-j]*y[j] for j in range(i+1)), ZERO)
            for i in range(min(len(x), len(y)))]


def inverse(x, lower):
    v = [1/positive(lower)]
    for i in range(1, len(x)):
        v.append(sum((v[i-j]*x[j] for j in range(1, i+1)), ZERO)/lower)
    return v


def phase(c, f, n=4):
    a = [c.upper()]
    f = f.absolute().upper()
    for i in range(1, n+1):
        a.append(a[-1]*f/i)
    return a


def centered(v, m, a):
    v, m = v.upper(), m.upper()
    return [ONE, v*a, v/2, (v*m).sqrt()/6, m/24], positive(1-v*a**2/2)


def correction(r, d):
    # E(1+E) = r, J = (1+2E)^(-1), l = 1+d E.
    W = positive(1-4*r[0].upper()).sqrt()
    e = [2*r[0]/(1+W)]
    for i in range(1, 5):
        cross = sum((e[i-j]*e[j] for j in range(1, i)), ZERO)
        e.append((r[i]+cross)/W)
    u = product(e, d)
    ix = inverse(u, 1-u[0].upper())
    dl = product([i*v for i, v in enumerate(u)], ix)
    J = inverse(scale(e[:3], 2), W)
    return u[:3], ix[:3], J, dl[3]/3, dl[4]/4


UNIT = [ONE, ZERO, ZERO, ZERO, ZERO]


def tilt(data, high, mid, far=False):
    z, t, tq, tr, g, B, Q, hb, vb, mb, hq, vq, mq, W = data
    for x in (t, B, Q, hb, vb, mb, hq, vq, mq):
        positive(x)
    D, rho, j = (Q, tq, ZERO) if high else (t*Q, ONE, z)
    d = cap(intersection(D/B, 1-z*rho/B))
    c = z*rho/B if far and high else cap(1-d)
    positive(d)
    # Remainders on the distant chart with r*W^i or t^q*W^i
    # always use the exponential envelope, never a bound on W alone.
    r = tq*z**2/D**2
    require(r.b*50 <= S, "large perturbation", r)
    w = (1+4*r).sqrt()
    e = 2*r/(1+w)
    dr = Interval(-32*S, 32*S) if far else W-z-2*(hq+j)
    dd = hq+j-hb
    ep = r*dr/w
    # On the distant chart only r*dr^2 has the power envelope.
    # Bound the subtracted term separately to avoid cancellation.
    epp = (r*dr**2-2*r*vq-2*ep**2)/w
    lam = 1+d*e
    hp = d*(dd*e+ep)/lam
    vp = d*((dd**2+vq-vb)*e+2*dd*ep+epp)/lam-hp**2
    h0 = positive(hb+hp)
    v = positive(vb+vp)
    root = v.sqrt()
    L = positive(Interval(max(z.a, root.a), max(z.b, root.b)))
    R = cap(v/L**2)
    if v.a >= (z**2).b:
        R = ONE
    elif v.b <= (z**2).a:
        R = cap(v/z**2)
    positive(R)

    # h0 is zeta*h on the lower chart and zeta*(q-h) on the upper.
    # Use reciprocals on the distant chart where zeta*q can diverge.
    if far:
        other = positive(9-z-h0)
        far_side = join(ZERO, z/other)
    else:
        other = positive(W-z-h0)
        far_side = z/other
    near_side = z/h0
    if high:
        ih, ig = far_side, near_side
        inv = L/(z+other)
        if far:
            inv = join(ZERO, inv)
    else:
        ih, ig = near_side, far_side
        inv = L/(z+h0)
    gamma = ih*R*inv**2  # reciprocal of Gamma
    t0 = maximum(mid*R, LOW*R*ih, (HIGH-1)*R*ig)
    if g.a > 0 and tr.b < S:
        # Factor out the untruncated geometric mean and variance.
        X = 1/g
        ph = tr*W/(1-tr)
        pv = tr*W**2/(1-tr)**2
        eh = (hp-ph)/(t*X)
        ev = (vp-pv)/(t*X**2)
        if (1+eh).a > 0:
            if not high:
                gamma = intersection(gamma, (1-t)*(1+ev)/((1+eh)*(1+t*eh)**2))
            if v.b <= (z**2).a and t.b < S:
                t0 = maximum(t0, (HIGH-1 if high else LOW)*(1+ev)/((1+eh)*(1-t)))
    T = t0.a//S
    require(T >= 20, "effective length", T)
    V = intersection(vb/L**2, R-vp/L**2)
    return (high, far, z, t, tq, tr, g, B, D, hq, hb, V, mb/L**4,
            vq/L**2, mq/L**4, r, dr, d, c, dd, w, lam, W, L, R, T, inv, gamma)


def angular(data, a):
    (high, far, z, t, tq, tr, g, B, D, hq, hb, V, M, vq, mq, r,
     dr, d, c, dd, w, lam, W, L, R, T, inv, gamma) = data
    b, bc = centered(V, M, a)
    u, uc = centered(vq, mq, a)
    require(uc.a*10 >= 7*S, "small Q")
    ib, iu = inverse(b, bc), inverse(u, uc)
    rj = product(phase(r, dr/L), product(iu, iu))
    cp = (W if far else W-z-hb) if high else hb
    cj = product(phase(c, cp/L), ib)
    dj0 = product(phase(d, dd/L), product(u, ib))
    dj = [smaller(x, y) for x, y in zip(dj0, add(UNIT, cj))]
    ej, ix, J, f3, f4 = correction(rj, dj)

    # A_P, y A_T, and the first orientation. The second orientation
    # after normalization is a convex combination of A_P and y A_T.
    ap = scale(add(UNIT, J), w/(1+w))
    sc = (ONE if high else tq)*z/B
    sb = (z+hq) if high else (W if far else W-z-hq)
    it = add(scale(UNIT, 1-sc), product(phase(sc, sb/L, 2), iu))
    at = product(product(J, it), scale(add(UNIT, ej), w/lam))
    x = (ONE if high else tq)*z/D
    y = x*(tq*t if high else 1/t)*z/B
    ai = positive((1+w-x+y/lam)/w)
    f1 = hq if high else (W if far else W-2*z-hq)
    f2 = W if far else (W if high else W-3*z)-hq-hb
    p1 = product(phase(x, f1/L, 2), iu)
    p2 = product(product(phase(y, f2/L, 2), product(iu, ib)), ix)
    amp = scale(add(add(UNIT, J), product(J, add(p1, p2))), 1/ai)
    A, H = [bigger(amp[i], ap[i], at[i]) for i in (1, 2)]

    # Upper and lower quartic bounds for the real part can differ.
    U = (M+3*V**2)/12
    F = (V*M).sqrt()/(6*bc)
    Cu = U-maximum(ZERO, V-U*a**2)**2/2
    Cd = V**2/(2*positive(1-V*a**2))
    if g.a > 0 and tr.b < S:
        X = 1/(g*L)
        Y = W/((1-tr)*L)
        F = smaller(F, bigger(t*(1+t)*X**3, tr*(1+tr)*Y**3)/6)
        Cu = smaller(Cu, fourth_geom(t)*X**4/12)
        Cd = smaller(Cd, fourth_geom(tr)*Y**4/12)
    return (((Cu+2*f4)/R).upper(), ((Cd+2*f4)/R).upper(), ((F+f3)/R).upper(), A, H)
