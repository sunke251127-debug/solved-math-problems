"""Exact cross-checks for global-activity.md and global-tail.md.

The uniform estimates use proofs, not extrapolation from this sample.
Run with python3 -B verify_global_activity.py.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from verify_envelope_minimum import TAGS, atoms, count
from verify_eventual import bend


@lru_cache(maxsize=8192)
def parts(p, s, q, x):
    """Bounded parts by convolution, avoiding inclusion-exclusion."""
    if x < 0:
        return 0
    if not q:
        return comb(s+x, s)
    return sum(parts(p, s, q-1, x-h) for h in range(min(p, x+1)))


def terms(p, tag, n, k):
    e, r, d = TAGS[tag]
    for h in range(e+1):
        u = k+r-h
        for i in range(u//2+1):
            q = u-2*i
            x = n-2*k-r-d-e+h-(p-2)*i
            if x >= 0:
                yield (h, i), comb(u-i, i)*parts(p, k+d, q, x)


def check_parts():
    checked = 0
    for p in (2, 3, 4, 5, 9, 34, 67):
        for s in (0, 1, 4, 17):
            for q in (0, 1, 2, 5, 9):
                before = 1
                for x in range(1, 55):
                    now = parts(p, s, q, x)
                    assert (s+x)*before <= x*now <= (s+x+q)*before
                    before = now
                    checked += 1
    print(f"{checked:,} exact two-sided coefficient increments.")


def compare_pair(p, tag, n, k, a, i, b, j):
    """Return the proof case and the two center indices used in (3)."""
    e, r, d = TAGS[tag]
    ell = p-2
    q, qp = k+r-a-2*i, k+r-b-2*j
    x = n-2*k-r-d-e+a-ell*i
    y = x+(i-j)*ell+b-a
    assert q >= 1 and qp >= -1 and x >= -2 and y >= 2
    if i <= j:
        if q >= 8*(qp+2):
            assert j-i >= 3 and q <= 4*(j-i-1)
            assert x+2-ell >= max(y-2, (j-i-1)*ell)
            return "shift-left", i+1, j-1
        if qp == -1:
            return "final", i, j-1
        return "ordered", i, j
    if x >= 0 and (y+1)**4 <= k*(x+1)**4:
        return "near", i, j
    assert ell > 0
    if ell >= 32:
        assert x+ell >= 0 and 3*ell//4-2 >= ell//2
        return "large", i-1, j
    c = 2 if ell == 1 else 1
    assert i-j >= c
    if y >= c*ell:
        assert qp-q+2 >= 2*c+1 and y-c*ell >= x-1
        return "balance", i-c, j+c
    assert ell >= 3 and -2 <= x <= 0
    return "edge", i-1, j


def upper(parts_count, capped, x, y):
    """Upper bound D(y)/D(x) from the two different sides of (5)."""
    if y >= x:
        return F(comb(parts_count+capped+y, y), comb(parts_count+capped+x, x))
    return F(comb(parts_count+y, y), comb(parts_count+x, x))


def pair_bound(p, tag, n, k, a, i, b, j, v, w):
    """Compare the old pair to the exact centers chosen by the proof.

    Drop excess bounded parts at cost p each, or fix new ones at zero.
    A single extra unrestricted part costs at most 1 + slack/s.
    Use the increment inequalities for the remaining changes of slack.
    """
    e, r, d = TAGS[tag]
    s = k+d
    f, g = k+r-a, k+r-b
    h = n-2*k-r-d-e
    before = comb(f-1-i, i)*comb(g+1-j, j)
    after = comb(f-v, v)*comb(g-w, w)
    result = F(before, after)
    for old, new, edge, delta, cells in ((i, v, a, -1, f), (j, w, b, 1, g)):
        y = h+edge-(p-2)*old-2*delta
        x = h+edge-(p-2)*new
        q_old = cells+delta-2*old
        q_new = cells-2*new
        assert min(x, y, q_old, q_new) >= 0
        if delta > 0:
            result *= F(s+y, s)
        result *= p**max(0, q_old-q_new)
        result *= upper(min(s, s+delta), min(q_old, q_new), x, y)
    return result


def check_transfers():
    sampled = Counter()
    tested = 0
    # k >= 81 ensures that a one-unit dimer cost needs at least two moves
    # in the unbalanced case. Use sparse high-edge samples for large p.
    for p in (2, 3, 4, 5, 7, 17, 33, 34, 38, 67):
        for tag, (e, r, d) in TAGS.items():
            k = 85 if p == 3 else 24
            if tag == "I":
                k += 1
            slacks = {0, 2, 3, 4, 5, p-3, p-2, p-1, p, 2*p-2, 2*p+3}
            if p <= 4:
                slacks.add((p-2)*(k//2+1)+3)
            for slack in sorted(slacks):
                n = 2*k+r+d+slack
                if n < 2*k+r+d:
                    continue
                left, center, right = (dict(terms(p, tag, n, v)) for v in (k-1, k, k+1))
                for z in (1, 10007):
                    value = sum(c*z**i for (_, i), c in center.items())
                    assert value == count(atoms(tag, p, k, z), n)
                    tested += 1
                for (a, i), x in left.items():
                    for (b, j), y in right.items():
                        case, v, w = compare_pair(p, tag, n, k, a, i, b, j)
                        den = center[a, v]*center[b, w]
                        assert den > 0
                        if case in ("edge", "large", "final"):
                            assert i+j == v+w+1
                        else:
                            assert i+j == v+w
                        bound = pair_bound(p, tag, n, k, a, i, b, j, v, w)
                        assert x*y*bound.denominator <= den*bound.numerator
                        sampled[case] += 1
    assert len(sampled) == 7
    print(f"{tested:,} independent counts and {sum(sampled.values()):,} pairs across all seven cases.")


def top(tag, n, k):
    """The coefficient of the highest possible power at p=1."""
    e, r, d = TAGS[tag]
    i = (k+r)//2
    return sum(comb(k+r-h-i, i)*comb(n-e-k-r+h+i, k+d)
               for h in range(e+1) if k+r-h >= 2*i and n-e-k-r+h+i >= k+d)


def check_slopes():
    for j in range(1, 202, 2):
        n = (j+1)//2+j+3
        left, mid, right = (top("IV", n, k) for k in (j-1, j, j+1))
        slope = F((j+1)*left*right, mid**2)
        assert slope == F(2, 3)*(1+F(2, j+2)) > F(2, 3)
        h = (j+1)//2
        assert F(4*h, (h+1)*(h+2)) <= F(2, 3)
        # First correction to the logarithmic derivative at infinity.
        def expansion(i):
            t = i//2
            return F(comb(i-t+1, t-1), comb(i-t, t)) if t else 0

        m = j+1
        correction = j*expansion(j-1)+(j+2)*expansion(j+1)-2*m*expansion(j)
        assert correction == F(m*(m*m+5), 6)
    print("101 finite witnesses above 2/3 and 101 exact corrections at infinity.")


def check_hermite_rates():
    """Extract the removable values from the recurrence, before simplifying."""
    # Only degrees zero and one are needed in each E_m.
    rows = [(F(1), F(0))]
    for m in range(1, 208):
        c, d = rows[m-2] if m >= 2 else (F(0), F(0))
        rows.append((2*c/m, (rows[m-1][0]+2*d)/m))
    for e, best, indices, runner, second in (
        (0, F(2, 3), [3, 5], F(3, 5), [7]),
        (1, F(40, 147), [10], F(15, 56), [12]),
    ):
        plain = [(F(0), F(0))] + rows
        values = ([(c, d+2*rows[i][0]) for i, (c, d) in enumerate(plain[:-1])]
                  if e else rows)
        peaks = {}
        for m in range(3, 205):
            c, d = values[m]
            det = c*c-values[m-3][0]*values[m+3][0]
            if c:
                assert det > 0
                continue
            assert d > 0 > det and (m-e) % 2 == 1
            h = (m-e-1)//2
            predicted = (F(4*h*(h+1), (h+2)*(h+3)**2) if e
                         else F(4*h, (h+1)*(h+2)))
            assert -4*det/d**2 == predicted
            peaks.setdefault(predicted, []).append(m)
        assert sorted(peaks, reverse=True)[:2] == [best, runner]
        assert peaks[best] == indices and peaks[runner] == second
    print("404 Hermite parity and rate checks from the two-term recurrence.")


def check_excess():
    """Compare all three normalized rows against the original atom formula."""
    def ordinary(r, s, m, q, x):
        return sum(comb((r+j)//2, j)*(2*q)**j*comb(s+w, w)*q**w*x**j
                   for w in range(m//2+1) for j in [m-2*w])

    tests = 0
    for tag, (e, shift, degree) in TAGS.items():
        for k in (16, 17, 21):
            for u, v in ((1, 4), (5, 3), (31, 2)):
                q, x = F(1, v*v), F(v, 2*u)
                raw = [atoms(tag, 1, k+h, u*u) for h in (-1, 0, 1)]
                for m in range(3, 12):
                    twice = 3*k+2*degree+shift+e+m
                    if twice % 2:
                        continue
                    counts, profiles = [], []
                    for h, row in zip((-1, 0, 1), raw):
                        r, s, t = k+shift+h, k+degree+h, m-3*h
                        assert 0 <= t < r
                        f = ordinary(r, s, t, q, x)
                        if e:
                            f = ordinary(r, s, t-1, q, x) + 2*x*ordinary(r-1, s, t, q, x)
                        actual = count(row, twice//2)
                        assert f * u**r * F(v)**(t-e) == actual
                        counts.append(actual)
                        profiles.append(f)
                    a, b, c = counts
                    l, mid, right = profiles
                    assert b > 0 and F(a*c, b*b) == l*right/mid**2
                    tests += 1
    print(f"{tests} exact three-row excess comparisons in all four orientations.")


def check_dimer_signs(limit=54):
    """Recover every determinant from overlapping hits in the word automaton."""
    from check_index import literal_rows

    def product(a, b):
        out = Counter()
        for i, x in a.items():
            for j, y in b.items():
                out[i+j] += x*y
        return out

    matrices = (
        ((24, 60, 18, 0), (64, 132, 33, 1), (56, 92, 19, 1), (16, 20, 4, 0)),
        ((8, 32, 18, 2), (32, 92, 33, 1), (40, 80, 17, 1), (16, 20, 4, 0)),
    )
    centers = changes = bounds = edges = 0
    for tag, (base, first, second) in {
        "I": ("10", "001", "011"), "II": ("01", "110", "100"),
        "III": ("01", "001", "011"), "IV": ("10", "110", "100"),
    }.items():
        e, shift, degree = TAGS[tag]
        rows = literal_rows(base, first, limit)
        assert rows == literal_rows(base, second, limit)
        for (n, k), b in rows.items():
            if not k:
                continue
            r, s = k+shift, k+degree
            m = 2*n-2*s-r-e
            det = product(b, b)
            det.subtract(product(rows.get((n, k-1), {}), rows.get((n, k+1), {})))
            assert all(t <= r and (v >= 0 or t == r) for t, v in det.items())
            assert (det[r] < 0) == bool(r % 2 and m >= 3)
            centers += 1
            l = r//2
            if r % 2 == 0:
                assert det[r] > 0
                if e:
                    w = n-e-s-l
                    coeff = sum(c*(l-1)**i*w**j for i, row in enumerate(matrices[shift])
                                for j, c in enumerate(row))
                    assert w >= 0 and coeff > 0
                    assert (det[r-1]*(s+w)*(s+1)*(w+1)*(w+2)
                            == coeff*comb(s+w, w)**2)
                    edges += 1
            elif m < 3:
                assert not rows.get((n, k+1))
            else:
                w = n-e-s-l-1
                h = comb(s+w+1, s-1)*comb(s+w, s+1)
                assert -det[r] == h > 0 and det[r-1] > 0
                rate = F((k+1)*h, b[l]**2)
                assert rate == F((k+1)*s*w*(s+w+1)*(w+1),
                                 (s+1)*(w+2)*((l+1)*(w+1)+e*(s+w+1))**2)
                assert rate < F(4, k+1)+F(8, m+4)
                profile = (F(4*w*(w+1), (w+2)*(w+3)**2) if e
                           else F(4*w, (w+1)*(w+2)))
                peak, runner, best = ((F(40, 147), F(15, 56), (10,)) if e
                                      else (F(2, 3), F(3, 5), (3, 5)))
                assert m == 2*w+1+e and rate <= profile*(1+F(w, k+1))
                assert profile*w <= 4 and (profile == peak) == (m in best)
                assert profile <= (peak if m in best else runner)
                assert rate <= profile+F(4, k+1)
                slope = F(4*w*(w+r+2), (w+1)*(w+2)*(r+2))
                cap = F(4, 3) if r == 1 else (F(24, 25) if r == 3
                                              else F(2*(r+4), 3*(r+2)))
                assert rate <= slope <= cap
                assert (rate == slope) == bool(s == k+1)
                changes += 1
                if l:
                    assert (24*s*(s+w+1)*det[r-2]
                            >= h*l*(l+1)*(l+2)*(5*l+3)*(w+2))
                    bounds += 1
    print(f"{centers} three-bit determinants through length {limit}, both splits. "
          f"{changes} sign changes, {edges} boundary coefficients, {bounds} root bounds.")


def check_candidates():
    tests = 0
    for j in range(3, 30, 2):
        for p in {1, j//2, j-1}:
            lo, hi = F(0), F(j**4)
            assert bend(p, j, lo, lo) > 0 > bend(p, j, hi, hi)
            for _ in range(44):
                t = (lo+hi)/2
                if bend(p, j, t, t) > 0:
                    lo = t
                else:
                    hi = t
            assert bend(p, j, lo, lo) > 0 >= bend(p, j, hi, hi)
            if j == 3 and p == 1:
                def quartic(t):
                    return 4*t**4-10*t**3-30*t**2-16*t-3

                assert quartic(lo) < 0 <= quartic(hi)
            assert bend(j, j, hi, hi) > 0
            tests += 1
    print(f"{tests} rational isolations, including the quartic at P=1, j=3.")


if __name__ == "__main__":
    check_parts()
    check_transfers()
    check_slopes()
    check_hermite_rates()
    check_excess()
    check_dimer_signs()
    check_candidates()
