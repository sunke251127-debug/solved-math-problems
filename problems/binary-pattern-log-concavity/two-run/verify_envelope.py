"""Independent checks for the extrema over all four orientations and lengths.

All comparisons of endpoints, column limits and finite gaps use integer
arithmetic. Floating point suggests trial boxes and separately tests the
asymptotic orientation terms by numerical quadrature.
"""
from fractions import Fraction

from triple.rigorous import S
from verify_density import box, power
from verify_wide import TYPES, limits


def profile(p, t, e, power_fn=pow):
    """Direct, unscaled mu, V and DV of density-shape.md."""
    x = t/(1+t)
    q = power_fn(x, p)
    R = q/(1-q)
    m = t-p*R
    b = (p-2)-2*m
    b = b/2
    W = t*(1+t)
    w = W-p*p*R*(1+R)
    j = W*(1+2*t)-p**3*R*(1+R)*(1+2*R)
    f = e*(1-e*e)
    mu = 2+t+m+b*(1-e)
    V = W+e*w+b*b*f
    J = W*(1+2*t)+e*j-3*b*w*f+b**3*f*(3*e*e-1)
    return mu, V, 2*V*V-mu*J


def suggest(p, M):
    """Use the lower sign change of Q to locate F=0, float hints only."""
    l, r = 0., p/8.
    for _ in range(60):
        t = (l+r)/2
        a, b = .58, 1.-1.e-10
        for _ in range(55):
            e = (a+b)/2
            y, v, q = profile(p, t, e)
            if q < 0:
                b = e
            else:
                a = e
        if M*y*y > 8*v:
            r = t
        else:
            l = t
    return t, e


def enclose(p, M):
    """Prove global Z_p(8/M) lies inside the interval. M is integral."""
    t0, e0 = suggest(p, M)
    D = 10**18
    a, b = round(D*t0), round(D*e0)

    def sample(e):
        def evaluate(i):
            mu, v, _ = profile(p, box(i, i, D), e, power)
            return M*mu**2-8*v

        def locate(upper):
            lo, hi = a-D//10**6, a+D//10**6
            while hi-lo > 1:
                mid = (lo+hi)//2
                val = evaluate(mid)
                if (val.a <= 0 if upper else val.b < 0):
                    lo = mid
                else:
                    hi = mid
            return hi if upper else lo

        l, h = locate(False), locate(True)
        assert 0 < l < h and evaluate(l).b < 0 and evaluate(h).a > 0
        t = box(l, h, D)
        x = t/(1+t)
        mu, _, q = profile(p, t, e, power)
        # Take the reciprocal before exponentiating, also for very small x^p.
        z = (1-e*e)/(4*e*e)*t*t*(1-power(x, p))**2*power(1/x, p)
        return q, z, mu

    lo, hi = b-2000000, b+2000000
    while hi-lo > 1:
        mid = (lo+hi)//2
        v = sample(box(mid, mid, D))[0]
        if v.a > 0:
            lo = mid
        elif v.b < 0:
            hi = mid
        else:
            lo, hi = mid-5, mid+5
            break
    e = box(lo, hi, D)
    assert 0 < e.a < e.b < S
    left, right = sample(e.lower())[0], sample(e.upper())[0]
    assert left.a > 0 > right.b, (p, M, left, right)
    return sample(e)[1:]


def check_contacts():
    # M, minimizing p, a rounded value of B_P(M), and of the contact density.
    data = (
        (8, 55, "1.187190203e6", "11.801426"),
        (10, 72, "1.596896524e7", "13.640916"),
        (12, 92, "1.869891334e8", "15.673871"),
        (16, 136, "2.019359101e10", "19.419354"),
        (24, 250, "1.450435414e14", "27.257801"),
        (32, 396, "7.645265559e17", "35.120447"),
        (48, 784, "1.413217161e25", "50.912498"),
        (64, 1301, "2.016390767e32", "66.818197"),
        (96, 2720, "2.932309589e46", "98.724752"),
        (128, 4650, "3.450789394e60", "130.633817"),
        (256, 17492, "3.212464428e116", "258.496061"),
    )
    for M, p, approx, y0 in data:
        left, (z, y), right = [enclose(i, M) for i in (p-1, p, p+1)]
        assert z.b < min(left[0].a, right[0].a)
        for h in (z.a, z.b):
            assert abs(Fraction(h, S)/Fraction(approx)-1) < Fraction(1, 10**9)
        for h in (y.a, y.b):
            assert abs(Fraction(h, S)-Fraction(y0)) < Fraction(1, 2*10**6)
        if M == 8:
            assert 1187190202759*S < z.a*10**6 <= z.b*10**6 < 1187190202760*S
    print(f"{len(data)} globally minimizing integer lengths isolated by strict neighbor tests.")


def exact(P, u, K):
    """Use the closed sum, independently of the recurrence for the determinants."""
    from math import comb
    j = K+1-K%2
    c = sum(comb(j-i, i)*P**(j-2*i)*u**i for i in range(j//2+1))
    return min(Fraction(K+1, K+2), Fraction(j+1, j+2)*(1-(j+1)*u**j/c**2))


def check_columns():
    values = ((-2, 3), (4, 9), (4, 9), (87, 112), (87, 112),
              (3464, 3969), (3464, 3969), (9, 10))
    for K, val in enumerate(values, 1):
        assert exact(1, Fraction(1), K) == Fraction(*val)
    count = 0
    for P in (1, 2, 4, 11):
        for u in map(Fraction, ("0", "1/4", "2/3", "1", "7/5", "20", "1281/7", "1000000")):
            cut = [exact(P, u, k) for k in range(1, 33)]
            for p in (P, P+1, 2*P+2, 3*P+10):
                for _, _, edge, shift, extra in TYPES:
                    for z in {Fraction(0), u/3, u}:
                        g = limits(p, z.numerator, z.denominator, edge, shift, extra, 60)[1]
                        best = min(g[33:])
                        for K in range(32, 0, -1):
                            best = min(best, g[K])
                            assert best >= cut[K-1]
                            if p == P and z == u and extra and cut[K-1] < Fraction(K+1, K+2):
                                assert best == cut[K-1]
                            count += 1
    print(f"{count:,} exact fixed-column comparisons across lengths and activity caps.")


def check_refinement():
    """Identify the extra initial factor in the refined binomial sum."""
    from collections import Counter
    from itertools import product
    from math import comb

    count = 0
    for n in range(2, 16):
        hist = Counter()
        for bits in product("01", repeat=n-1):
            word = "".join(bits)+"1"
            extra = sum(word.startswith("011", i) for i in range(n))
            score = extra+sum(word.startswith("10", i) for i in range(n))
            hist[score, extra+(word[0] == "1")] += 1
            count += 1
        other = Counter()
        for k in range(n+1):
            for r in range((k+2)//2+1):
                if n-k-2+r >= k:
                    other[k, r] = comb(k+2-r, r)*comb(n-k-2+r, k)
        assert hist == other, n
    print(f"{count:,} words checked against the initial-bit refinement.")


def check_finite():
    """Cross-check against the literal overlapping-hit oracle at small lengths."""
    from verify_dimer import evaluate, rows
    count = 0
    for p in range(1, 6):
        for base, bit, *_ in TYPES:
            for a in (1, p+1):
                pattern = bit*a+str(1-int(bit))*(p+2-a)
                for n, hist in enumerate(rows(base, pattern, 20), 1):
                    for z in map(Fraction, ("0", "1/4", "2/3", "1")):
                        row = evaluate(hist, n, z.numerator, z.denominator)
                        for k in range(1, len(row)-1):
                            if not row[k]:
                                continue
                            gap = (k+1)*(1-Fraction(row[k-1]*row[k+1], row[k]**2))
                            assert gap > exact(p, z, k)
                            count += 1
    print(f"{count:,} literal finite gaps above the two-candidate infimum.")


def signed_score(p, k, zroot, x, target, edge, shift, extra, steps=220):
    """Midpoint test of the new orientation terms. Work directly with the
    original quadratic roots. Factor the common amplitude from each arc,
    and accumulate the second difference before summing to avoid cancellation.
    """
    from cmath import asinh, exp as cexp, phase
    from math import fsum, log, log1p, sin, sqrt
    from verify_activity import amplitude

    v = x/(1-x)**2
    h = asinh(amplitude(p, x)/(2*zroot)).real
    shift_n = edge+shift*p/2+extra/(1-x)
    span = 14/sqrt(k*v)
    arrays = [[] for _ in range(7)]
    for i in range(steps):
        phi = span*(i+.5)/steps
        w = x*cexp(1j*phi)
        u = (1-x)/(1-w)
        common = complex(-log1p(4*v*sin(phi/2)**2)/2, phase(u)-phi*x/(1-x))
        amp = u**(1+extra)*cexp(k*common+1j*(edge+extra+shift*p/2-shift_n)*phi)
        a = asinh(amplitude(p, w)/(2*zroot))
        root = zroot*w**(p/2)
        lam, neg = root*cexp(a), -root*cexp(-a)
        pos = amp*(lam+edge)/(lam-neg)*cexp((k+shift)*(a-h))
        minus = -amp*(neg+edge)/(lam-neg)*cexp(-(k+shift)*(a+h))
        c = u*cexp(1j*(1+p/2)*phi)
        step = c*cexp(a-h)
        back = c*cexp(-a-h)
        d = step-1
        for arr, val in zip(arrays, (pos, pos*d, -pos*d/step, pos*d*d/step,
                                     minus/back, minus, minus*back)):
            arr.append(val.real)

    b, right, left, diff, low, mid, high = map(fsum, arrays)
    main = log1p(diff/b+(right/b)*(left/b))
    second = log1p(low/(b+left))+log1p(high/(b+right))-2*log1p(-mid/b)
    return log(second/(log1p(-target/(k+1))-main))


def check_short():
    from verify_activity import amplitude, central, height
    count = 0
    k = 10**8
    for p in (2, 3, 4, 5, 7):
        for target in (0., .25):
            x, tau = central(p, k, target)
            h = height(p, x)
            A = amplitude(p, x)

            def score(tag, j):
                return signed_score(p, j, k/tau, x, target, *TYPES[tag][2:])

            base = score(2, k)
            for tag in (0, 1, 3):
                edge, shift, extra = TYPES[tag][2:]
                value = k*(score(tag, k)-base)
                predicted = extra*h/(h-target)-shift*tau*A-2*edge*tau/x**(p/2)
                assert abs(value-predicted) < .001
                count += 1
            cross = k*(score(3, k+1)-score(0, k))
            predicted = 1+h/(h-target)+2*tau/x**(p/2)
            assert 0 < cross and abs(cross-predicted) < .001
            count += 1
    print(f"{count} numerical orientation and parity corrections checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_columns()
    check_finite()
    check_refinement()
    check_short()
    check_contacts()
