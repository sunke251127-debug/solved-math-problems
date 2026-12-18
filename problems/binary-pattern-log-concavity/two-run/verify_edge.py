"""Independent exact checks of the low-column expansions in edge-laws.md."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from classify_patterns import Automaton, Model
from fixed_column import analyze, cycle_lengths, newton, triples
from verify_families import require


def diff(xs, deg):
    return sum((-1)**(deg-i)*comb(deg, i)*xs[i] for i in range(deg+1))


def models(pairs):
    for base, direction in product(("01", "10"), ("01", "10")):
        patterns = tuple(direction[0]*a+direction[1]*b for a, b in pairs)
        yield Automaton((base,), patterns), int(base == direction == "10")


def shape(pairs):
    (a, a2, *_), (b, b2, *_) = (sorted(line) for line in zip(*pairs))
    d = a+b-2
    holes = sum(not any(i >= x and j >= y for x, y in pairs)
                for i in range(a, max(x for x, _ in pairs))
                for j in range(b, max(y for _, y in pairs)))
    return d, holes, a2+b2-a-b


def predicted(pairs, z):
    d, holes, h = shape(pairs)
    return F(d+2)-F(2*holes, d)-2*z*h/d**2-2*z*z*int(len(pairs) == 2)/d**3


def two_pole_example():
    """Compare the exact crossing in edge-expansion §5.3 to binomial coefficients."""
    from math import comb

    def mass(j):
        return 1 + F(-1, 2)**j

    count = 0
    for s in range(1, 42):
        delta = 1 - mass(s-1)*mass(s+1)/mass(s)**2
        lengths = {s+1, 3*s, s*2**s}
        if s % 2:
            root = s + F((2**s-1)**2, 9*2**(s-1))
            lengths.update((int(root), int(root)+1))
        for n in lengths:
            a, b, c = (comb(n, j)*mass(j) for j in (s-1, s, s+1))
            psi = 1 - (s+1)*a*c/(s*b*b)
            require(psi == delta + (1-delta)/(n-s+1), "two poles", s, n)
            if s % 2:
                require(psi*(root-n) > 0 or psi == 0 == root-n, "exact crossing", s, n)
            else:
                require(psi > 0, "even column", s, n)
            count += 1
    print(f"Two analytic terms: {count} exact adjacent ratios.")


def slopes():
    small = [(i, m-i) for m in range(3, 6) for i in range(1, m)]
    sets = [p for p in combinations(small, 2) if shape(p)[0]]
    sets += [((1, 2), (3, 2), (2, 3)), ((2, 2), (1, 4), (2, 5), (5, 3)),
             ((3, 3), (3, 4), (3, 5)), ((1, 3), (1, 11), (1, 12))]
    count = 0
    for pats in sets:
        d, holes, h = shape(pats)
        if len(pats) == 2:
            (a, b), (u, v) = pats
            require(holes == max(0, -(a-u)*(b-v)) and predicted(pats, F(1)) != 0,
                    "two thresholds", pats)
        for src, e in models(pats):
            require(cycle_lengths(src) == [1, 1], "zero-score cycles")
            for s, z in product((4, 7, 11), (F(0), F(1, 2), F(1), F(7, 3))):
                k = s-e
                start = (len(src.edges)-2)*(k+2)+1
                data = list(triples(src, k, z, start+2*s+2))[start-1:]
                P = [s*b*b-(s+1)*a*c for a, b, c in data]
                Q = [s*b*b for a, b, c in data]
                require(len(newton(P)) <= 2*s and len(newton(Q)) == 2*s+1,
                        "degree", pats, s, z)
                # Leading coefficient of a degree j polynomial = Delta^j / j!.
                observed = F(2*s*diff(P, 2*s-1), diff(Q, 2*s))
                require(observed == predicted(pats, z), "slope", pats, s, z, observed)
                count += 1
    print(f"One-sided slopes: {count:,} integer/rational comparisons in all four models.")


# The pair (a,b) denotes a+b*z in Q[z]/(z^2+z-3/2). Only rational arithmetic.
def at_critical(values):
    a = b = F(0)
    for i, coef in reversed(list(enumerate(newton(values)))):
        # Descending Newton evaluation with (z-i)/(i+1).
        a, b = coef+(3*b/2-i*a)/(i+1), (a-(i+1)*b)/(i+1)
    return a, b


def critical():
    require(at_critical([i*i for i in range(3)]) == (F(3, 2), F(-1)), "field")
    count = 0
    for src, e in models(((1, 2), (1, 3))):
        last = None
        for s in range(6, 14):
            k = s-e
            start = (len(src.edges)-2)*(k+2)+1
            P1, P2, den = [], [], []
            # P,Q have degree <=2*k in the extra mark, so these samples suffice.
            for z in range(2*k+1):
                data = list(triples(src, k, z, start+2*s))[start-1:]
                P = [s*b*b-(s+1)*a*c for a, b, c in data]
                Q = [s*b*b for a, b, c in data]
                den.append(diff(Q, 2*s))
                P1.append(diff(P, 2*s-1))
                P2.append(diff(P, 2*s-2))
            require(at_critical(P1) == (0, 0) and len(set(den)) == 1,
                    "first-order cancellation", s)
            beta = tuple(v*(2*s)*(2*s-1)/den[0] for v in at_critical(P2))
            if last is not None:
                require(tuple(u-v for u, v in zip(beta, last)) == (F(41, 2), F(-3)),
                        "critical slope", src.base, src.extra, s, beta, last)
                count += 1
            last = beta
    print(f"Critical weight: {count} exact second-order differences over Q(sqrt(7)).")


def transitions():
    src = Automaton(("10",), ("011", "0111"))
    for z, first in [(F(4, 5), None), (F(5, 6), 2296), (F(1), 183)]:
        result = analyze(src, 8, z)
        tail, = result.tails
        require([r.value for r in result.prefix] == [None, 1], "prefix", z)
        require([r.value for r in tail.comparisons] == ([1, -1] if first else [1]),
                "tail sign", z)
        if first:
            require(tail.start+tail.comparisons[-1].lo == first, "first", z, first)
    count = 0
    for a, direction, m, z in product(("01", "10"), ("up", "down"),
                                      (3, 5), (F(1, 2), F(1))):
        model = Model(a, direction, m)
        k = 20 if a == "01" and direction == "down" else 19
        _, s, _, p, _ = model.coordinates(k, 0)
        result = analyze(model.representative(), k, z, F(k+1, s+1))
        tail, = result.tails
        labels = []
        for r in result.prefix + tail.comparisons:
            if not labels or labels[-1] != r.value:
                labels.append(r.value)
        require(labels == [None, 1, -1], "weighted", model, z, labels)
        n = tail.start+tail.comparisons[-1].lo
        delta = (1-model.bounds(k, z)[1])/s
        # Test |n*|delta| - (p+1+p/sqrt(p^2+4z))| < 10^-4 without rounding.
        v = n*delta-p-1
        eps = F(1, 10000)
        require(0 < (v-eps)**2*(p*p+4*z) < p*p < (v+eps)**2*(p*p+4*z)
                and v > eps, "large index scale", model, z, n)
        count += 1
    print(f"Transitions: three examples at k=8, {count} large-column scale checks.")


if __name__ == "__main__":
    two_pole_example()
    slopes()
    critical()
    transitions()
