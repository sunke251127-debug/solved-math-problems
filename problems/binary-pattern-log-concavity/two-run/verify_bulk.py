"""Independent cycle, row and residue-moment checks for bulk-laws.md."""

from collections import Counter
from itertools import product
from math import comb, gcd
from bulk_test import Model, divisible


def require(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def words(k):
    return ("".join(w) for w in product("01", repeat=k))


def periodic_score(patterns, word):
    bits = word*((max(map(len, patterns))+len(word))//len(word)+1)
    return sum(bits.startswith(p, i) for p in patterns for i in range(len(word)))


def cycle_test(patterns, m):
    # All simple cycles have length at most the number of states.
    a = periodic_score(patterns, "0")
    return gcd(*(periodic_score(patterns, s)-a*k
                 for k in range(1, m.N+1) for s in words(k)))


def literal(patterns, n):
    v = Counter()
    for u in words(n-1):
        w = u+"1"
        v[sum(w.startswith(p, i) for p in patterns for i in range(n))] += 1
    return [v[j] for j in range(max(v)+1)]


def append(patterns, n, scores):
    # Track suffixes of full pattern length, computing the score on append.
    a = {("", 0): 1}
    L = max(map(len, patterns))
    for _ in range(n):
        b = Counter()
        for (v, k), x in a.items():
            for bit in "01":
                w = v+bit
                h = sum(i for p, i in zip(patterns, scores) if w.endswith(p))
                b[w[-L:], k+h] += x
        a = b
    out = Counter()
    for (w, k), x in a.items():
        if w.endswith("1"):
            out[k] += x
    return [out[i] for i in range(max(out)+1)]


def moments(row, d, order):
    for j in range(order+1):
        dist = [0]*d
        for i, x in enumerate(row):
            dist[i % d] += x*comb(i, j)
        if len(set(dist)) > 1:
            return False
    return True


def verify():
    all_patterns = list(words(2))+list(words(3))
    tally = Counter()
    for mask in range(1, 1 << len(all_patterns)):
        pats = [p for j, p in enumerate(all_patterns) if mask >> j & 1]
        m = Model(pats)
        v = m.decide()
        d = v.period
        require(cycle_test(pats, m) == d, "cycles", pats, d)
        row = literal(pats, 6)
        require(row == m.row(6), "words", pats)
        tally[v.status, d] += 1
        if d < 2:
            continue
        a = periodic_score(pats, "0")
        residues = {(i-a*(6-m.L)) % d for i, c in enumerate(row) if c}
        require(sorted(residues) == list(v.residues), pats, v)
        if v.status == "missing":
            continue
        n = m.L*(m.degree+2)
        long = append(pats, n, [1]*len(pats))
        require(long == m.row(n), pats, n)
        result = moments(long, d, m.degree)
        require(result == divisible(long, d, m.degree+1) == (v.status == "balanced"), pats, v)

    expected = {("balanced", 1): 3816, ("balanced", 2): 34, ("bounded-width", 0): 55,
                ("missing", 2): 6, ("missing", 3): 4, ("missing", 4): 2,
                ("unbalanced", 2): 152, ("unbalanced", 3): 20, ("unbalanced", 4): 6}
    require(tally == expected, tally)
    print("All 4,095 nonempty subsets of lengths 2 and 3: 3,850 balanced, "
          "178 unbalanced, 12 missing, 55 bounded-width.")

    delayed = Model(("00", "10", "000", "011", "101", "110"))
    require([moments(delayed.row(60), 2, j) for j in range(4)] == [True]*3+[False])
    for pats, scores in ((("0", "1", "01"), (0, 1, 2)),
                         (("01", "10"), (2, 2)),
                         (("10", "011", "0111"), (1, 1, 1))):
        m = Model(pats, scores)
        for n in (8, 16, 48):
            require(append(pats, n, scores) == m.row(n), pats, n)

    for n in range(2, 51):
        row = Model(("01", "001", "101")).row(n)
        for k in range(n+1):
            b = comb(n-2, k-1) if k else 0
            c = b if k % 2 else comb(n-2, k)+2*b
            require(c == (row[k] if k < len(row) else 0), k, n)
    print("Independent closed forms, integer scores and delayed imbalance verified.")


if __name__ == "__main__":
    verify()
