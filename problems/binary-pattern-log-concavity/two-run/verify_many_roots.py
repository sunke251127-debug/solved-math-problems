"""Reproduce the finite claims in many-roots.md with integer arithmetic.

Use prefix states (independent of the dimer expansion) for the quartic
and the small quadratic cases. For degrees 1 through 12 use the exact
coefficient formula and integer sign witnesses. No root finder is used.
"""

from math import comb
from pathlib import Path

from check_index import literal_rows
from verify_small_sign import formula, times


CASES = [("10", "0", 1, 1, 0), ("01", "1", 1, 0, 0),
         ("01", "0", 0, 0, 0), ("10", "1", 0, 0, 1)]


def determinant(rows):
    left, middle, right = rows
    det = times(middle, middle)
    det.subtract(times(left, right))
    return {i: v for i, v in det.items() if v}


def signs(det, points):
    assert len(points) == max(det)+1 and points[0] == 0
    assert all(a < b for a, b in zip(points, points[1:]))
    for j, z in enumerate(points):
        assert (-1)**j * sum(c*z**i for i, c in det.items()) > 0


def splits(p, direction, limit):
    base, first, *_ = CASES[direction]
    last = str(1-int(first))
    for i in range(1, p+2):
        yield literal_rows(base, first*i+last*(p+2-i), limit)


def rows_at(table, direction, p, n, k):
    rows = [table[n, j] for j in range(k-1, k+2)]
    assert rows == [formula(p, n, j, *CASES[direction][2:]) for j in range(k-1, k+2)]
    return rows


def quartic(pages):
    values = [(1620279811079752344, 36077582618112, 52080),
              (1118769038951619464, 8199450595080, 120),
              (601557728853596664, 1254033620424, 0)]
    for i, row in enumerate(values):
        assert all(f"| {17+i} | " + " | ".join(map(str, row)) + " |" in page
                   for page in pages)
    for table in splits(16, 2, 64):
        rows = rows_at(table, 2, 16, 64, 18)
        assert rows == [{i: v for i, v in enumerate(row) if v} for row in values]
        signs(determinant(rows), [0, 10**5, 10**6, 10**9, 10**13])
    print("Quartic: 17 splits, all nine entries and five strict signs.")


def quadratics(pages):
    minima = {}
    for index, (_, _, e, rho, d) in enumerate(CASES):
        for table in splits(6, index, 37):
            for k in range(10, 17):
                r, t = k+rho, 2*k+rho+d
                n = t+4
                rows = rows_at(table, index, 6, n, k)
                b, mid, right = r-1-e, comb(n, 4), comb(n, 2)
                left = comb(n, 6)-b
                c = (r-2-e)*comb(t-2, 2)+e*(t-3)
                assert rows == [{0: left, 1: c}, {0: mid, 1: b}, {0: right}]
                det = determinant(rows)
                assert det[0] > 0 and det[2] == b*b
                margin = (left*b+c*mid)*right-4*mid*mid*b
                if k >= 11:
                    assert margin > 0
                    minima[k] = min(margin, minima.get(k, margin))
                if index == 2 and k == 10:
                    assert det[1]**2-4*det[0]*det[2] == -3069478800
                    assert [324*det[i] for i in range(3)] == [
                        146556**2+3069478800, -2*162*146556, 162**2]
                if index == 2 and k == 11:
                    assert det == {0: 148681000, 1: -256750, 2: 100}
                    signs(det, [0, 1024, 2048])
    values = ",".join(str(minima[k]) for k in range(11, 16))
    assert all(values in page for page in pages)
    assert 462*12*230 == 77*552*30 and 8*380*6*207 == 760*9*552
    assert 99*77*207+760*230*100 > 4*100*230*207
    assert comb(26, 6) >= 2200 and comb(26, 5) >= 100
    print("Quadratic: 28 pattern pairs, k = 10..16. Minimum margins:", values)


def several_degrees():
    # Much smaller than the sufficient bounds (1). A power of two
    # near each geometric mean gives a candidate. Prove every sign.
    k = 400
    for degree in range(1, 13):
        m, e = divmod(degree, 2)
        ell = 4*degree
        n = 2*k+m*ell+(ell-1 if e else ell//2)
        for _, _, eps, rho, d in CASES:
            rows = [formula(ell+2, n, j, eps, rho, d) for j in range(k-1, k+2)]
            det = determinant(rows)
            assert max(det) == degree
            assert all((-1)**i*det[i] > 0 for i in range(degree+1))
            ratio = [-det[i-1]//det[i] for i in range(1, degree+1)]
            points = [0] + [1 << ((a*b).bit_length()//2) for a, b in zip(ratio, ratio[1:])]
            signs(det, points + [3*ratio[-1]+10])
    print("Degrees 1..12, all four orientations, exact sign changes at k = 400.")


if __name__ == "__main__":
    texts = [Path(__file__).with_name(f"many-roots{suffix}.md").read_text(encoding="utf-8")
             for suffix in ("", ".zh-CN")]
    quartic(texts)
    quadratics(texts)
    several_degrees()
