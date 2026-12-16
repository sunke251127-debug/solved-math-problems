"""Independent checks for the twelve weighted pairs with a four-letter block."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb


def literal(n, base, extra):
    hist = Counter()
    for bits in product("01", repeat=n-1):
        word = "".join(bits) + "1"
        h = sum(word[i:i+4] == extra for i in range(n-3))
        k = h + sum(word[i:i+2] == base for i in range(n-1))
        hist[k, h] += 1
    return hist


def distributions(base, extra, limit):
    """Append one letter at a time and remember only the last three."""
    state = {("", 0, 0): 1}
    for n in range(1, limit+1):
        nxt, hist = Counter(), Counter()
        for (suffix, k, h), weight in state.items():
            for bit in "01":
                tail = suffix + bit
                hit = int(tail == extra)
                t = k + hit + int(tail.endswith(base))
                nxt[tail[-3:], t, h+hit] += weight
                if bit == "1":
                    hist[t, h+hit] += weight
        assert sum(hist.values()) == 2**(n-1)
        yield n, hist
        state = nxt


@cache
def tiles(r, boundary):
    """Place h dimers first. Each remaining monomer costs either 1 or 2."""
    terms = Counter()
    for j in range(max(0, r-boundary), r+1):
        for h in range(j//2+1):
            ways = comb(j-h, h)
            for u in range(j-2*h+1):
                terms[j+u, h] += ways * comb(j-2*h, u)
    return terms


@cache
def kernel(n, boundary, shift, degree):
    counts = Counter()
    for k in range(n+1):
        for (delay, h), ways in tiles(k+shift, boundary).items():
            top = n-boundary-delay
            if k+degree <= top:
                counts[k, h] += ways * comb(top, k+degree)
    return counts


def evaluate(hist, n, num, den):
    """Return den**k times the row at z=num/den, using only integers."""
    row = [0]*(n+2)
    for (k, h), count in hist.items():
        assert 0 <= h <= k
        row[k] += count * num**h * den**(k-h)
    return row


def comparisons(hist, n, boundary, shift, degree, num, den):
    b = evaluate(hist, n, num, den)
    mass = [1, den*(2+boundary)]
    for _ in range(n+shift):
        mass.append(2*den*mass[-1]+num*den*mass[-2])
    checked = 0
    for k in range(1, n+1):
        assert (b[k] > 0) == (2*k+shift+degree <= n)
        if b[k]:
            s, r = k+degree, k+shift
            assert (s+1)*mass[r]**2*b[k-1]*b[k+1] < s*mass[r-1]*mass[r+1]*b[k]**2
            # Sharp uncut bound across all orientations at this same z.
            assert 3*den*(k+1)*(b[k]**2-b[k-1]*b[k+1]) > (2*den-num)*b[k]**2
            checked += 1
        else:
            assert not b[k+1]
    return checked


def main():
    direct = rows = tested = 0
    weights = ((0, 1), (1, 97), (1, 3), (1, 2), (5, 6), (96, 97), (1, 1))
    for base, start, a in product(("01", "10"), "01", range(1, 4)):
        extra = start*a + str(1-int(start))*(4-a)
        boundary = int(base[0] != start)
        shift = int(base == "10" and start == "0")
        degree = int(base == "10" and start == "1")
        for n, hist in distributions(base, extra, 80):
            if n <= 12:
                assert hist == literal(n, base, extra)
                direct += 2**(n-1)
            assert hist == kernel(n, boundary, shift, degree), (base, extra, n)
            rows += 1
            for num, den in weights:
                tested += comparisons(hist, n, boundary, shift, degree, num, den)
    print(f"{direct} literal cases, {rows} joint distributions, "
          f"{tested} positive centers at seven rational weights.")


if __name__ == "__main__":
    main()
