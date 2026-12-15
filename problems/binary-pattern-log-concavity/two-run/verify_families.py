"""Independent literal, polynomial and equivalence checks. Python 3.10+."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from classify_patterns import Automaton, Model, classify, mismatch
from verify_kernel import row_z


def require(ok, *info):
    if not ok:
        raise AssertionError(info)


def literal(word, pats):
    return sum(word.startswith(p, i) for p in pats for i in range(len(word)))


def brute(n, a, extra):
    out = Counter()
    for bits in product("01", repeat=n-1):
        word = "".join(bits)+"1"
        out[literal(word, a), literal(word, extra)] += 1
    return out


def tiling_row(model, n):
    out = Counter()
    for k in range(n+2):
        r, s, N, p, e = model.coordinates(k, n)
        for j, val in enumerate(row_z(r, s, N, p, e)):
            require(val >= 0 and (val == 0 or k >= j), model, n, k, j, val)
            if val:
                out[k-j, j] = val
    return out


def weighted(row, z):
    kmax = max(i+j for (i, j) in row)
    values = [F(0)]*(kmax+2)
    for (i, j), v in row.items():
        values[i+j] += z**j*v
    return values


def verify_weight(model, n, row, z):
    values = weighted(row, z)
    checked = 0
    for k in range(1, len(values)-1):
        a, b, c = values[k-1:k+2]
        r, s, N, p, e = model.coordinates(k, n)
        degree = (r-e+1)//2 if p == 1 and z else r-e
        require(bool(b) == (N >= s+degree), "support", model, z, n, k)
        if not b:
            continue
        lower, gamma = model.bounds(k, z)
        gap = 1 - a*c/b**2
        require((k+1)*gap > lower and (s+1)*gap > gamma, model, z, n, k)
        checked += 1
    return checked


def check_literal():
    count = rows = gaps = 0
    for m, base, direction in product(range(3, 9), ("01", "10"), ("up", "down")):
        model = Model(base, direction, m)
        table = [tiling_row(model, n) for n in range(1, 13)]
        for a in range(1, m):
            x, y = "01" if direction == "up" else "10"
            extra = (x*a+y*(m-a),)
            for n, auto in enumerate(Automaton((base,), extra).rows(12), 1):
                exact = brute(n, (base,), extra)
                require(exact == auto == table[n-1], "literal", base, extra, n)
                count += 2**(n-1)
                rows += 1
        # Beyond brute force, check the full joint laws, including all zero tails.
        for n, row in enumerate(model.representative().rows(50), 1):
            require(row == tiling_row(model, n), "kernel", model, n)
            require(sum(row.values()) == 2**(n-1), "row sum", model, n)
            for z in (F(0), F(1, 5), F(1, 2), F(1)):
                gaps += verify_weight(model, n, row, z)
    print(f"Literal enumeration: {count:,} word/model pairs, {rows:,} exact rows.")
    print(f"All four orientations through n=50: {gaps:,} weighted strict comparisons.")


def check_cutoffs():
    for a, direction, m, val, col in [
        ("10", "up", 3, F(8, 9), 1), ("01", "down", 3, F(7, 9), 2),
        ("01", "up", 3, F(0), 1), ("10", "down", 3, F(-2, 3), 1),
        ("10", "down", 4, F(1, 3), 1), ("01", "down", 4, F(45, 49), 2),
    ]:
        require(Model(a, direction, m).cutoff(1)[0] == (val, col), a, direction, m)
    fib = Model("10", "up", 3)
    require(fib.cutoff(2)[0] == (F(61, 64), 3), "second cutoff")
    require(fib.cutoff(4)[0] == (F(436, 441), 5), "fourth cutoff")
    cases = 0
    for a, direction, m, z in product(("10", "01"), ("up", "down"),
                                      (3, 4, 6, 15), map(F, (0, "1/5", "1/2", 1))):
        model = Model(a, direction, m)
        table = [model.bounds(k, z) for k in range(1, 81)]
        for k in range(1, 41):
            for i, result in enumerate(model.cutoff(k, z)):
                require(result == min((x[i], j) for j, x in enumerate(table[k-1:], k)),
                        "cutoff", model, k, z, i)
                cases += 1
    print(f"Cutoff comparisons against the first 80 columns: {cases:,}.")


def check_substitution():
    for base in ("10", "01"):
        for b in range(2, 12):
            # Permute adjacent thresholds to change the literal statistic.
            heights = list(range(3, b+2))
            for j in range(0, b-2, 2):
                heights[j], heights[j+1] = heights[j+1], heights[j]
            pats = ["11"+"0"*b]+["1"*(t-j)+"0"*j+"1"
                                   for j, t in enumerate(heights, 1)]
            src = Automaton((base,), pats)
            require(classify(src) == [Model(base, "down", 3)], "substitution", base, pats)
    for a, extra, target in [
        (("10",), ("11101", "1001", "11000"), "10"),
        (("01",), ("1011", "10011", "10000"), "01"),
        (("100", "101"), ("1011", "10011", "10000"), "10"),
        (("01",), ("0111", "0100"), "01"),
        (("01",), ("1011", "00111", "00100"), "01"),
    ]:
        src = Automaton(a, extra)
        model = Model(target, "down", 3)
        require(classify(src) == [model], "joint equivalence", a, extra)
        for n in range(1, 13):
            require(brute(n, a, extra) == tiling_row(model, n), "direct joint", a, extra, n)
    for a, extra in [("10", ("0111", "0100")), ("10", ("1011", "1100")),
                     ("10", ("001", "011")), ("01", ("1011", "1100"))]:
        require(not classify(Automaton((a,), extra)), "false equivalence", a, extra)
    print("Substitutions: both bases, sets of size 2 to 11, mixed and negative tests.")


def check_criteria():
    # Exhaust all type I candidates of the indicated lengths, then II+III pairs.
    total = 0
    for m, h in [(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)]:
        partial = [[(a, b, m+1+i-a-b) for a in range(1, m+i)
                    for b in range(1, m+1+i-a)] for i in range(h)]
        tail = [(a, m+h-a, 1) for a in range(1, m+h)]
        for forms in product(*partial, tail):
            pats = tuple("1"*a+"0"*b+"1"*(c if i < h else 0)
                         for i, (a, b, c) in enumerate(forms))
            A, B, C = zip(*forms)
            condition = (max(B[:-1]) < B[-1] and len(set(B)) == len(B)
                         and (max(C) == 1 or max(A) == 1))
            for base in ("01", "10"):
                found = mismatch(Automaton((base,), pats),
                                 Model(base, "down", m).representative()) is None
                require(condition == found, "type I", base, pats)
                total += 1
    for m in range(3, 11):
        for d, a in product(range(1, m+1), range(1, m)):
            e = m+1-d
            for v in range(1, m+1-a):
                b = m+1-a-v
                pats = ("0"*d+"1"*e, "0"*a+"1"*v+"0"*b)
                found = mismatch(Automaton(("01",), pats),
                                 Model("01", "down", m).representative()) is None
                condition = v < e and (b == 1 or a == d == 1)
                require(condition == found, "types II+III", pats)
                total += 1
    print(f"Structural criteria vs independent automata: {total:,} comparisons.")


def check_failures():
    for a, extra, n, k, expected in [
        ("10", ("110",), 9, 1, [9, 28, 91]),
        ("10", ("001", "011"), 5, 1, [1, 3, 11]),
        ("01", ("001", "011"), 3, 1, [1, 1, 2]),
        ("10", ("100", "110"), 4, 1, [4, 2, 2]),
        ("01", ("100", "110"), 7, 2, [7, 13, 29]),
        ("10", ("001", "011", "0001", "0111"), 11, 2, [1, 5, 26]),
        ("01", ("100", "110", "1000", "1110"), 16, 3, [16, 65, 267]),
    ]:
        x, y, z = weighted(brute(n, (a,), extra), F(1))[k-1:k+2]
        require([x, y, z] == expected and x*z > y*y, "counterexample", a, extra, n, k)
    print("Seven failures of ordinary log-concavity verified by literal counting.")


if __name__ == "__main__":
    check_literal()
    check_cutoffs()
    check_substitution()
    check_criteria()
    check_failures()
