"""Independent automaton tests for the run criterion and a moment obstruction."""

from itertools import product
from math import comb

from classify_patterns import Automaton, Model, mismatch
from run_equivalence import down_equivalent


def check(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def compositions(n, r, start=()):
    if r == 1:
        yield start+(n,)
    else:
        for j in range(1, n-r+2):
            yield from compositions(n-j, r-1, start+(j,))


def mixed_sets(m, h, t):
    choices = []
    for i in range(h+1):
        symbols = "101" if i < t else "01" if i == t else "010" if i == h else "0101"
        size = m+i+int(i < h)
        choices.append(["".join(c*v for c, v in zip(symbols, p))
                        for p in compositions(size, len(symbols))])
    yield from product(*choices)


def check_models():
    total = yes = certificates = 0
    for m, h in [(3, 1), (4, 1), (5, 1), (3, 2), (4, 2), (5, 2), (3, 3), (4, 3)]:
        target = Model("01", "down", m).representative()
        for t in range(h):
            for ws in mixed_sets(m, h, t):
                src = Automaton(("01",), ws)
                result = down_equivalent("01", ws, m)
                same = mismatch(src, target) is None
                check(result.equivalent == same, m, ws, result, same)
                check(1 <= result.rows <= result.states+1 <= h+2, m, ws, result)
                total += 1
                yes += int(same)
                if result.witness:
                    n, q, k, gap = result.witness
                    a, b = (list(obj.rows(n))[-1][q, k] for obj in (src, target))
                    check(a-b == gap != 0, m, ws, result, a, b)
                    certificates += 1
    check(total == yes+certificates, total, yes, certificates)
    print(f"Mixed replacements: {total:,} sets, {yes:,} equivalent,"
          f" {certificates:,} explicit signed witnesses checked.")

    for base in ("01", "10"):
        for pats, expected in [(("110",), True), (("1011", "10011", "10000"), True),
                               (("1011", "1100"), False), (("1101", "010"), False),
                               (("100", "111"), False), (("001",), False)]:
            result = down_equivalent(base, pats, 3)
            check(result.equivalent == expected, base, pats, result)
    # A very long pattern with only two distinct outgoing states.
    m = 100_000
    result = down_equivalent("01", ("0"+"1"*m, "01"+"0"*(m-1)), m)
    check(result.equivalent and result.states == 2, result)
    print("Two states suffice for a pair of length 100,001.")


def check_moments():
    base = ("01",)
    pats = ("0111", "01001", "000101", "001100")
    src, target = Automaton(base, pats), Model("01", "down", 3).representative()
    result = down_equivalent("01", pats, 3)
    check(result.witness == (12, 4, 0, -1), result)
    # With J marked by (1+y)^J, truncating modulo y^3 commutes
    # with a monic recurrence over Z[u,y]/(y^3).
    d = len(src.edges)+len(target.edges)
    for n, (s, t) in enumerate(zip(src.rows(d), target.rows(d)), 1):
        for i in range(3):
            def moment(a, q):
                return sum(v*comb(j, i) for (k, j), v in a.items() if k == q)
            for q in range(n//2+1):
                check(moment(s, q) == moment(t, q), n, i, q)
        if n < 12:
            check(s == t, n)
        if n == 12:
            delta = [s[4, j]-t[4, j] for j in range(n+1)]
            check(delta == [-1, 3, -3, 1]+[0]*(n-3), n, delta)
    print(f"First two conditional moments agree at all lengths ({d} rows suffice)."
          " The distributions differ at n=12.")


if __name__ == "__main__":
    check_models()
    check_moments()
