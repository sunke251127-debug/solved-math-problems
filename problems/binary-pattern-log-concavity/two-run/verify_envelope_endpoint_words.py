"""Independent word tests for envelope-endpoint.md. No finite differences here."""

from collections import Counter
from fractions import Fraction

from verify_dimer import rows, evaluate
from verify_wide import TYPES


def test_rows(base, extra, hist, edge, shift, d, z):
    p = len(extra)-2
    size = len(hist)
    a, b = z.numerator, z.denominator
    mass = [1, b*(p+edge)]  # b^r times W_r(1).
    for _ in range(size+1):
        mass.append(p*b*mass[-1]+a*b*mass[-2])
    prior = [0]*(size+2)
    total = drops = 0
    past = None
    for n, values in enumerate(hist, 1):
        row = evaluate(values, size, a, b)
        for k in range(1, n+1):
            if not row[k]:
                continue
            r, s = k+shift, k+d
            x, y, w = row[k-1:k+2]
            # Columns are scaled by b^k, so all ratios are unchanged.
            if not (p == 1 and d and k == 3 and z > Fraction(22, 5)):
                assert s*mass[r-1]*mass[r+1]*y*y > (s+1)*mass[r]**2*x*w, (
                    base, extra, n, k, z)
                total += 1
            if p >= 3 and r >= 3 and past is not None:
                # E Y precedes (1/4+L)Y. The prefix at n-1 omits that word length.
                t = n+1-edge
                assert (t-1)*past[k]*(y+4*prior[k]) >= t*y*(4*prior[k]-3*past[k])
            if p >= 3 and r >= 8 and w > 0 and (p != 3 or r >= 16):
                # The length prefix at score k is (LY)_t.
                delta = (s+1)*prior[k]*w-(s+2)*prior[k+1]*y
                assert 100*(p+1)*delta >= 3*y*w, (base, extra, n, k, z)
                drops += 1
        prior = [v+w for v, w in zip(prior, row)]
        past = row
    return total, drops


def test_words():
    weights = [Fraction(s) for s in ("0", "1", "3/2", "2", "5/2", "3", "7/2", "4",
                                      "4.4", "4.413436023838113", "4.5")]
    seen = checks = drops = 0
    for base, bit, edge, shift, d in TYPES:
        for p in (1, 2, 3, 4, 5, 6, 7, 9, 17, 41):
            for split in sorted({1, 1+p//2, p+1}):
                extra = bit*split+str(1-int(bit))*(p+2-split)
                hist = list(rows(base, extra, 48 if p > 2 else 72))
                seen += 1
                for z in weights:
                    a, b = test_rows(base, extra, hist, edge, shift, d, z)
                    checks += a
                    drops += b
    print(f"From words: {seen} pattern pairs, {checks:,} strict column bounds "
          f"and {drops:,} insertion bounds.")


def third_counts(extra, limit):
    """Keep the last two letters and discard scores >4 permanently."""
    state = {("", 0, 0): 1}
    for _ in range(limit):
        nxt, hist = Counter(), Counter()
        for (pair, k, m), num in state.items():
            for bit in "01":
                word = pair+bit
                hit = int(word == extra)
                score = k+int(word.endswith("10"))+hit
                if score <= 4:
                    nxt[word[-2:], score, m+hit] += num
                    if bit == "1":
                        hist[score, m+hit] += num
        yield hist
        state = nxt


def third_gap(hist, z):
    a, b, c = evaluate(hist, 4, z.numerator, z.denominator)[2:5]
    return 4*(1-Fraction(a*c, b*b))


def check_sparse():
    """Cross-check the critical asymptotics using literal binomial sums."""
    from verify_envelope_steps import evaluate, derivative, triple, step, polynomial

    coeff = polynomial(step, 8, 5)
    lead, c5 = coeff[6], [-v for v in coeff[5]]
    a, b = Fraction(22, 5), Fraction(9, 2)
    for _ in range(160):
        q = (a+b)/2
        if evaluate(lead, q) < 0:
            a = q
        else:
            b = q
    scale = 10**36

    def grid(value):
        return Fraction(int(value*scale), scale)

    root = grid(a)
    slope = evaluate(derivative(lead), root)
    A = grid(evaluate(c5, root)/slope)
    B = grid(8*slope**2/(5*(2*root+1)**4*evaluate(c5, root)))

    def gap(x, z):
        a, b, c = triple(x, z, 1)
        return 4*(1-a*c/b**2)

    def loss(x, y, t):
        eps = A*t
        z = root+eps
        col = Fraction(4, 5)*(1-4*z**3/(1+2*z)**2)
        return (col-min(gap(x, z), gap(y, z)))/(B*eps**2)

    checks = 0
    for x in (10**5, 10**8, 10**12):
        for y in (x+1, x+97, 2*x, 3*x, x*x):
            mid = (Fraction(1, x)+Fraction(1, y))/2
            for sign in (-1, 1):
                z = root+A*mid+sign*Fraction(5000, x*x)
                assert sign*(gap(y, z)-gap(x, z)) > 0
            assert abs(loss(x, y, Fraction(1, x))-1) < Fraction(100, x)
            assert abs(loss(x, y, mid)-Fraction(4*x*y, (x+y)**2)) < Fraction(100, x)
            checks += 1
    print(f"{checks} sparse switches and normalized losses from binomial sums.")


def test_solver():
    from sharp_bound import past_endpoint, sharp, strict, threshold
    from verify_envelope import exact

    left, right = map(Fraction, ("4.413436023838113", "4.413436023838114"))
    assert not past_endpoint(left) and past_endpoint(right)
    assert sharp(1, 2, left) == (exact(1, left, 2), [])
    assert sharp(1, 3, right)[1] == [(31746793705039717,)*2]
    assert sharp(2, 2, "9/2") == (Fraction(623, 1690), [])
    assert sharp(1, 7, "9/2") == (Fraction(881431, 6372450), [])
    assert sharp(4, 10, "9/2") == (Fraction(11, 12), [])
    assert not strict(1, 2, 5, exact(1, Fraction(5), 2))
    assert not strict(1, 3, "4.5", "-125649346850/59373120667")
    assert strict(1, 3, "4.5", "-3")
    for arg in (-1, 0, Fraction(1, 2)):
        try:
            sharp(2, 2, "4.5", min_word=arg)
        except ValueError:
            continue
        raise AssertionError(arg)
    assert sharp(1, 2, "4.5", min_word=11, stride=10**30)[1] == [(10**30+11,)*2]
    assert sharp(1, 2, "4.5", min_word=283, stride=10**30)[1] == [(283,)*2]
    count = 0
    for p in (1, 2, 3, 6, 17):
        for k in range(1, 16):
            cap = Fraction(k+1, k+2)
            for target in (Fraction(1, 5), Fraction(1, 2), cap):
                lo, hi = threshold(p, k, target)
                assert 0 <= hi-lo <= Fraction(1, 10**14)
                assert exact(p, lo, k) >= target >= exact(p, hi, k)
                if k % 2 and target == cap:
                    assert hi == lo == 0
                if hi <= Fraction(9, 2):
                    assert strict(p, k, lo, target)
                    assert not strict(p, k, hi+Fraction(1, 10**16), target)
            for z in (Fraction(0), Fraction(9, 8), Fraction(2), Fraction(13, 4),
                      Fraction(4), Fraction(22, 5), Fraction(9, 2)):
                estimate = exact(p, z, k)
                value, spans = sharp(p, k, z)
                if p == 1 and k in (2, 3) and z == Fraction(9, 2):
                    assert value < estimate and spans == [(283, 283)]
                else:
                    assert value == estimate and not spans
                    assert sharp(p, k, z, min_word=10**10) == (estimate, [])
                assert strict(p, k, z, value) == (not spans)
                assert strict(p, k, z, value-Fraction(1, 10**30))
                assert not strict(p, k, z, value+Fraction(1, 10**30))
                count += 1
    print(f"Exact solver: {count} infima, open and closed boundaries, high targets.")


def test_third():
    from sharp_bound import column_candidates, sharp, strict
    for extra in ("100", "110"):
        counts = list(third_counts(extra, 3650))
        for z, index in [(Fraction("4.42"), 3642), (Fraction("4.5"), 283)]:
            value, spans = sharp(1, 2, z)
            assert spans == [(index, index)] and value < min(column_candidates(1, 2, z))
            for n in range(6, 3651):
                g = third_gap(counts[n-1], z)
                assert g >= value and (g == value) == (n == index)
            for start in (1, index-1, index, index+1, 3650):
                at = max(index, start)
                gap = third_gap(counts[at-1], z)
                assert sharp(1, 3, z, min_word=start) == (gap, [(at, at)])
                assert not strict(1, 2, z, gap, min_word=start)
                assert strict(1, 2, z, gap-Fraction(1, 10**32), min_word=start)
            for start, stride in ((2, 2), (1, 5), (7, 13), (199, 109)):
                # The whole progression is increasing after its first member
                # beyond the unrestricted minimum. Check both sides directly.
                stop = min(3650, index+stride)
                oracle = [(third_gap(counts[n-1], z), n)
                          for n in range(start, stop+1, stride) if n >= 6]
                if oracle[-1][1] < index:
                    continue
                best = min(oracle)[0]
                winners = [n for gap, n in oracle if gap == best]
                opts = dict(min_word=start, stride=stride)
                assert sharp(1, 3, z, **opts) == (best, [(winners[0], winners[-1])])
                assert not strict(1, 2, z, best, **opts)
            big = 10**50
            later, span = sharp(1, 2, z, min_word=big)
            assert span == [(big, big)] and value < later < min(column_candidates(1, 2, z))
        weights = list(map(Fraction, ("0", "1/3", "1", "4.42", "4.5", "20", "400")))
        for n in range(7, 3651):
            gaps = [third_gap(counts[n-1], z) for z in weights]
            assert all(x > y for x, y in zip(gaps, gaps[1:]))
        for z in map(Fraction, ("4.4", "4.413436023838113", "5", "20", "400")):
            col = min(column_candidates(1, 3, z))
            x, y = [third_gap(counts[i], z) for i in (-2, -1)]
            if z < Fraction(9, 2):
                assert col < y < x
            else:
                assert x < y < col
    print("Both splits through n=3650, 43,728 strict weight comparisons, tails up to 10^50.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    test_words()
    test_third()
    check_sparse()
    test_solver()
