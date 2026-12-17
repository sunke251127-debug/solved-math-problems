"""Exact certificates for density.md and density-onset.md. Python 3.10+.

Floating point supplies small boxes to try and never decides a sign.
All tests use outward fixed-point intervals or integers. S = 2^68.
"""

from collections import Counter

from triple.rigorous import Interval as I, ONE, S


def box(a, b, d=1):
    return I(a*S//d, -(-b*S//d))


def intersect(a, b):
    if a.b < b.a or b.b < a.a:
        return None
    return I(max(a.a, b.a), min(a.b, b.b))


def power(x, p):
    result = ONE
    while p:
        if p % 2:
            result = result*x
        p //= 2
        x = x*x
    return result


def correction(u, y, x):
    """Prove C + A/4 < 0 at every stationary minimum with H <= 1.

    Use u = 1-e and y = (1+t)/(b*u). The letters U, L, K below divide
    the second, third and fourth cumulants by u*b^j. Only an upper bound
    is needed on K. Return None if the box needs subdivision.
    """
    e = 1-u
    D = 3*e*e-1
    F = e*(1+e)
    M = 1+box(199, 200, 100)*y
    a = u*y*y*x
    w = a*box(97, 100, 100)
    U = a+e*w+F
    if (D-2*u*M).b <= 0:
        return "orientation"
    if (u*M*M-U).a > 0:
        return "height"
    j = a*y*u*(1+x)
    L = j*(1+e*box(0, 1))+F*(D-3*u*w)
    if intersect(M*L, 2*U*U) is None:
        return "stationarity"
    L = intersect(L, 2*U*U/M)
    if L is None:
        return "stationarity"
    if L.a <= 0:
        return None
    H = intersect(u*M*M/U, 4*u*(U**3)/L**2)
    if H is None or H.a > S:
        return "height"
    H = I(H.a, min(H.b, S))
    g = a*(u*y)**2*(1+4*x+x*x)
    K = g*(1+e)+F*(D**2-6*e*u*F+3*(u*w)**2-6*u*w*D)
    T = 2*U*K/L**2
    bound = (H-H**2/2+H*(2*e-99*x/100)*F/U+T
             +(3-T)*u*y*y*(1-x)**2/(4*U)-5*ONE/2)
    return "negative" if bound.b < 0 else None


def check_correction():
    stack = [(0, box(0, 28, 100), box(0, 6), box(0, 1))]
    counts = Counter()
    while stack:
        depth, *args = stack.pop()
        result = correction(*args)
        if result:
            counts[result] += 1
            continue
        assert depth <= 44, args
        i = max(range(3), key=lambda j: (8, 1, 1)[j]*(args[j].b-args[j].a))
        l, r = args[i].a, args[i].b
        mid = (l+r)//2
        for part in (I(l, mid), I(mid, r)):
            args[i] = part
            stack.append((depth+1, *args))
    print(f"First correction and rounding: {sum(counts.values()):,} boxes.", dict(counts))


def critical_data(v, u, e, p):
    """v=1/p, u=(t+1/2)/p. Cumulants divided by p^j, at H=1.

    For the tail p >= 256, take p=0 as a flag and bound x^p directly.
    Return the two implicit equations, the type IV correction, and
    numerator and denominator of the activity.
    """
    t = u-v/2
    x = t/(u+v/2)
    if p:
        q = power(x, p)
    else:
        assert u.b*1000 <= 86*S
        q = box(0, 1, 100000)
    y = q/(1-q)
    w = u*u-v*v/4
    w1 = y*(1+y)
    m = t-y
    r = w-w1
    j = 2*u*w-w1*(1+2*y)
    g = w*(v*v+6*w)-w1*(1+6*w1)
    c = ONE/2-v
    B = c-m
    f = e*(1-e*e)
    D = 3*e*e-1
    M = 2*v+t+c*(1-e)+e*m
    V = w+e*r+B*B*f
    F = M*M-V
    J = 2*u*w+e*j-3*B*r*f+B**3*f*D
    Q = 2*V*V-M*J
    K = w*(v*v+6*w)+e*g-4*B*j*f+3*r*r*f-6*B*B*r*f*D+B**4*f*(D*D-6*e*f)
    E = (1-e)*e*r+B*B*f*(1-2*e)
    civ = K/(2*V*V)-(2*w+E)/V-2
    a = (1-e*e)*t*t*(1-q)**2
    b = 4*e*e*v*v*q
    return F, Q, civ, a, b


def seed(p):
    """Floating point hints. Neither convergence nor monotonicity is used."""
    l, r = 0, p/8
    for _ in range(64):
        t = (l+r)/2
        w = t*(1+t)
        q = (t/(1+t))**p
        y = q/(1-q)
        wy = p*p*y*(1+y)
        m = t-p*y
        s = w-wy
        j = w*(1+2*t)-p*wy*(1+2*y)
        c = p/2-1
        b = c-m
        lo, hi = .58, 1-1e-10
        for _ in range(56):
            e = (lo+hi)/2
            f = e*(1-e*e)
            M = 2+t+c*(1-e)+e*m
            V = w+e*s+b*b*f
            J = w*(1+2*t)+e*j-3*b*s*f+b**3*f*(3*e*e-1)
            if 2*V*V < M*J:
                hi = e
            else:
                lo = e
        if M*M > V:
            r = t
        else:
            l = t
    return e, (t+.5)/p


def bracket(v, e, p, d, lo, hi):
    """Enclose the unique length root F=0 for this whole box of (v,e)."""
    def f(i):
        return critical_data(v, box(i, i, d), e, p)[0]

    assert f(lo).b < 0 and f(hi).a > 0, (v, e, p)

    def refine(upper):
        l, r = lo, hi
        while r-l > 1:
            m = (l+r)//2
            value = f(m)
            if (value.a <= 0 if upper else value.b < 0):
                l = m
            else:
                r = m
        return r if upper else l

    a = refine(False)
    b = refine(True)
    assert f(a).b < 0 and f(b).a > 0
    return critical_data(v, box(a, b, d), e, p)


def enclose(p, lo, hi, sample):
    """Bracket the second equation on the F=0 curve. Compare by cross products."""
    assert sample(lo.lower())[1].a > 0, p
    assert sample(hi.upper())[1].b < 0, p
    _, _, civ, a, b = sample(I(lo.a, hi.b))
    if p and p <= 98:
        assert (civ+1).b < 0, p
    else:
        assert (civ+1).a > 0, p
        assert (civ+1).b < S//4, p  # type I at height 1 in envelope-finite.md
    if p == 55:
        assert (1000*a-1187190198*b).a > 0
        assert (1000*a-1187190207*b).b < 0
    else:
        assert (a-1187224*b).a > 0, p
    if p == 56:
        assert (a-1187225*b).b < 0
    if p == 98:
        assert (1000000*(civ+1)).b < -92*S
    if p == 99:
        assert (1000000*(civ+1)).a > 1344*S


def check_thresholds():
    d = 10**14
    for p in range(14, 256):
        e, u = seed(p)
        a, b = round(d*e), round(d*u)
        v = box(1, 1, p)
        lo = box(a-10, a-10, d)
        hi = box(a+10, a+10, d)
        if p >= 99:
            assert 2*p*(b-200) > 7*d  # (t+1/2)/p > 7/(2p), hence x > 3/4
        enclose(p, lo, hi, lambda y: bracket(v, y, p, d, b-200, b+200))
    print("Individual critical weights and type IV signs for p=14,...,255.")
    n = 256
    for i in range(n):
        v = box(i, i+1, 256*n)
        # Trial interval for e. Every sign is checked on the closed box.
        j = 892470-1150000*(2*i+1)//(2*256*n)
        lo = box(j-600, j-600, 10**6)
        hi = box(j+600, j+600, 10**6)
        assert 2*77*10**7*S > 7*v.b*10**10  # same strict x bound on the tail
        enclose(0, lo, hi, lambda y: bracket(v, y, 0, 10**10, 77*10**7, 859*10**6))
    print("All p >= 256 via 256 intervals in 1/p.")
    print("Minimum at p=55 in (1187190.198, 1187190.207). Type IV changes at p=99.")


def finite_example():
    """An exact finite gap below every fixed-column limit, all four types."""
    from fractions import Fraction
    from verify_wide import closed, TYPES

    p, z, k, n = 55, 1200000, 301, 3552
    for _, _, edge, shift, d in TYPES:
        c = [1, p+edge]
        for _ in range(k+5):
            c.append(p*c[-1]+z*c[-2])
        # The selector theorem covers the rest of the infinite tail.
        for j in range(k, k+4):
            r = j+shift
            delta = c[r]**2-c[r-1]*c[r+1]
            limit = (1+Fraction((j+d)*delta, c[r]**2))*Fraction(j+1, j+d+1)
            assert 10000*limit > 9963
        left, center, right = (closed(p, z, 1, edge, shift, d, n, i)
                               for i in (k-1, k, k+1))
        assert min(left, center, right) > 0
        gap = (k+1)*(1-Fraction(left*right, center*center))
        assert 10000*gap < 9962
    print("Four finite gaps below 0.9962, all corresponding column limits above 0.9963.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_correction()
    check_thresholds()
    finite_example()
