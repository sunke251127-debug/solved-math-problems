"""Tests for the all-length fixed-column method. No floating point."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from classify_patterns import Automaton, Model
from exact_transition import threshold
from fixed_column import analyze, cycle_lengths, evaluate, newton, signs, sign
from verify_families import brute, require


def lookup(runs, i):
    found = [s.value for s in runs if s.lo <= i and (s.hi is None or s.hi >= i)]
    require(len(found) == 1, "not a partition", runs, i)
    return found[0]


def check_signs():
    rng = Random(176)
    tested = 0
    for degree in range(18):
        for _ in range(12):
            coeffs = [rng.randrange(-10**5, 10**5) for _ in range(degree+1)]
            runs = signs(coeffs)
            for i in range(151):
                require(lookup(runs, i) == sign(evaluate(coeffs, i)), "signs", coeffs, i)
                tested += 1
    huge = 10**55+147
    for roots in [(), (0, 0), (0, 1, 2), (2, 5, 6, 11, 29),
                  (1, 3, 3, 4, 5, huge, huge, huge+1, 4*huge)]:
        f = lambda i: prod(i-r for r in roots)
        p = newton(f(i) for i in range(len(roots)+1))
        runs = signs(p)
        for r in (0, *roots):
            for i in range(max(0, r-2), r+3):
                require(lookup(runs, i) == sign(f(i)), roots, i, runs)
                tested += 1
    print(f"Finite differences: {tested:,} checks, including repeated and 56-digit roots.")


def verify_case(src, k, z, level, cap):
    result = analyze(src, k, z, level)
    ndirect = 0
    for n, row in enumerate(src.rows(cap, limit=k+1), 1):
        counts = [sum(val*z.denominator**i*z.numerator**j for (i, j), val in row.items()
                      if i+j == t) for t in range(k-1, k+2)]
        if n <= 8:
            literal = brute(n, src.base, src.extra)
            require(row == {ij: v for ij, v in literal.items() if sum(ij) <= k+1},
                    "direct", src.base, src.extra, n)
        if n < result.tails[0].start:
            check = lookup(result.prefix, n)
        else:
            i, r = divmod(n-result.tails[0].start, len(result.tails))
            tail = result.tails[r]
            require([evaluate(p, i) for p in tail.columns] == counts,
                    "polynomial", src.base, src.extra, n, k, z)
            check = lookup(tail.comparisons, i)
        a, b, c = counts
        if b:
            g = (k+1)*(1-F(a*c, b*b))
            opt = result.minimum
            require(check == sign(g-level) and opt is not None
                    and (opt.value is None or opt.value <= g),
                    "gap", src.base, src.extra, n, k, z)
            if opt.attained == n:
                require(g == opt.value, "minimum", n)
        else:
            require(check is None, "support", n)
        ndirect += n > result.rows_computed
    return ndirect


def check_extrapolation():
    count = cases = 0
    for base, extra in [
        (("10",), ("00",)), (("01",), ("11", "000")), (("11",), ("00",)),
        (("10",), ("001", "011")), (("01",), ("11101", "1001", "11000")),
        (("01",), ("0", "1")), (("10",), ("110", "0001", "1010")),
        (("010",), ("101", "000", "111")), (("01",), ("01",)),
        (("10", "01"), ("0000", "111", "11")),
    ]:
        src = Automaton(base, extra)
        for k, z in product((1, 2, 4), (F(0), F(2, 3), F(1), F(7, 3))):
            count += verify_case(src, k, z, F(2-k, 3), 95)
            cases += 1
    try:
        cycle_lengths(Automaton(("000",), ("111",)))
    except ValueError:
        pass
    else:
        raise AssertionError("a branching zero-score component must be rejected")
    print(f"Automata: {cases} cases, {count:,} extra rows beyond the proof samples.")


def check_bounds():
    count = 0
    for a, direction, m, k, z in product(("01", "10"), ("up", "down"),
                                         (3, 4, 9), (1, 2, 3, 5, 8),
                                         (F(0), F(1, 2), F(1))):
        model = Model(a, direction, m)
        exact = analyze(model.representative(), k, z).minimum
        require(exact is not None and exact.attained is None
                and exact.value == model.bounds(k, z)[0],
                "bound", a, direction, m, k, z, exact)
        count += 1
    transitions = 0
    for p, k in product((1, 2, 3, 10, 127), (1, 3, 7, 13, 17)):
        check_transition(p, k)
        transitions += 1
    for p, k in ((1, 31), (4, 35), (17, 25)):
        check_transition(p, k)
        transitions += 1
    result = analyze(Automaton(("10",), ("001", "011")), 1)
    require(result.minimum.value is None, "unbounded below")
    result = analyze(Automaton(("10",), ("100", "1000000")), 1)
    require(result.minimum.value == F(-1, 162) and result.minimum.attained == 10,
            "attained minimum")
    result = analyze(Automaton(("01",), ("01",)), 1)
    require(result.minimum is None, "empty support")
    print(f"All-length checks: {count} sharp limits, {transitions} exact transitions, "
          "unbounded, attained and empty cases.")


def check_transition(p, k):
    src = Model("10", "up", p+2).representative()
    result = analyze(src, k)
    end = threshold(p, k)+1
    runs = result.tails[0].comparisons
    start = result.tails[0].start
    require(end > start and lookup(runs, end-1-start) == 1
            and lookup(runs, end-start) == (0 if p == k == 1 else -1)
            and lookup(runs, end+1-start) == -1, "threshold", p, k)
    require([s.value for s in runs if s.value is not None] ==
            ([1, 0, -1] if p == k == 1 else [1, -1]), "extra changes", p, k)


if __name__ == "__main__":
    check_signs()
    check_extrapolation()
    check_bounds()
