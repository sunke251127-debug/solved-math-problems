"""Independent integer checks for the all-length cutoff theorem.

This program checks finite examples. The four polynomial certificates
listed in the theorem note perform the infinite-domain reductions.
"""

from itertools import accumulate, product
from math import comb

from row_recurrence import mixed_rows


def literal_check():
    """From bit strings directly, including the initial zero-run boundary."""
    checked = 0
    for m in range(2, 10):
        for n, expected in enumerate(mixed_rows(m, 12), 1):
            for a in range(1, m):
                pattern = "0"*a + "1"*(m-a)
                values = [0] * len(expected)
                for bits in product("01", repeat=n-1):
                    w = "".join(bits) + "1"
                    score = sum(w.startswith(q, i) for i in range(n)
                                for q in ("10", pattern))
                    values[score] += 1
                    checked += 1
                assert expected == values, (m, n, pattern)
    print(f"Literal pattern/word pairs: {checked:,}")


def times_kernel(a, shift):
    """Multiply by x^shift/(1-x)^2, truncated to the input length."""
    return ([0]*shift + list(accumulate(accumulate(a))))[:len(a)]


def times_m(a, p):
    u = times_kernel(a, 2)
    v = times_kernel(a, p+2)
    return [x-y for x, y in zip(u, v)]


def capital_t(a, h):
    """Numerators for T_A at all n. The corresponding denominators are a."""
    return [h*x for x in accumulate(a[:-1], initial=0)]


def check_tiling(p, rows, limit):
    old = [1] + [0]*limit
    cur = [0] + [min(t, p+1) for t in range(1, limit+1)]
    gains = shifts = 0
    for k in range(1, (limit-1)//2+1):
        single = times_m(cur, p)
        double = times_kernel(old, p+2)
        nxt = [x+y for x, y in zip(single, double)]
        t0 = capital_t(cur, k)
        t1 = capital_t(single, k+1)
        t2 = capital_t(double, k+1)
        tn = capital_t(nxt, k+1)
        for n in range(2*k+1, limit+1):
            assert rows[n-1][k] == nxt[n], (p, k, n)
            assert single[n] >= 4 * double[n], (p, k, n)
            if double[n]:
                if n < limit:
                    assert t2[n]*single[n+1] <= t1[n+1]*double[n], (p, k, n)
                    assert single[n+1]*double[n-1] <= single[n]*double[n], (p, k, n)
                assert t2[n]*single[n] <= (t1[n] + single[n])*double[n], (p, k, n)
                shifts += 1
            if k >= 11:
                assert 3*(t0[n]*single[n]-t1[n]*cur[n]) >= cur[n]*single[n], (p,k,n)
                assert 15*(t0[n]*nxt[n]-tn[n]*cur[n]) >= 2*cur[n]*nxt[n], (p,k,n)
                gains += 1
        old, cur = cur, nxt
    return gains, shifts


def verify(limit=240):
    positions = gains = shifts = 0
    for m in range(2, 27):
        p = m-2
        rows = list(mixed_rows(m, limit))
        leading = [p+1, p*(p+1)+1]
        for _ in range(limit):
            leading.append(p*leading[-1] + leading[-2])
        for n, row in enumerate(rows, 1):
            degree = n-1 if m == 2 else (2*n-2)//3 if m == 3 else (n-1)//2
            assert len(row) == degree+1 and min(row) > 0 and sum(row) == 2**(n-1)
            if m == 2:
                assert row == [comb(n-1, k) for k in range(n)]
            for k in range(1, degree+1):
                right = row[k+1] if k < degree else 0
                square = row[k]**2
                gap_num = (k+1) * (square-row[k-1]*right)
                c = leading[k]**2
                assert c*gap_num > (c + (-1)**k*p*k)*square, (m,n,k)
                # The largest lower bound over cutoffs r <= k occurs at r=k.
                j = k if k % 2 else k+1
                c_odd = leading[j]**2
                assert c_odd*gap_num > (c_odd-p*j)*square, (m,n,k)
                positions += 1
        if p >= 3:
            added, shifted = check_tiling(p, rows, limit)
            gains += added
            shifts += shifted
    print(f"Column and cutoff bounds (m=2..26, n<= {limit}): {positions:,} cases")
    print(f"One-tile and combined gains (k>=11): {gains:,} cases")
    print(f"Two-tile correction (positive denominator): {shifts:,} cases")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    literal_check()
    verify()
