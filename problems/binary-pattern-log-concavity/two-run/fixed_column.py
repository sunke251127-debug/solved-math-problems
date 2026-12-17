"""Exact all-length analysis of a fixed column of a pattern-count array.

See fixed-column.md. Works in particular if either group contains 01 or 10.
Uses only integer arithmetic and fractions. No root approximations or length cap.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from math import factorial, lcm

from classify_patterns import Automaton


def cycle_lengths(automaton):
    """Strong components of the zero-score graph, with edge multiplicities."""
    edges = [[v for v, i, j in pair if i+j == 0] for pair in automaton.edges]
    reverse = [[] for _ in edges]
    for u, destinations in enumerate(edges):
        for v in destinations:
            reverse[v].append(u)
    # Iterative Kosaraju. Do not assume all states are zero-cost reachable.
    seen, finish = set(), []
    for root in range(len(edges)):
        stack = [(root, False)]
        while stack:
            u, done = stack.pop()
            if done:
                finish.append(u)
            elif u not in seen:
                seen.add(u)
                stack.append((u, True))
                stack.extend((v, False) for v in edges[u])
    seen.clear()
    cycles = []
    for root in reversed(finish):
        if root in seen:
            continue
        stack, group = [root], set()
        while stack:
            u = stack.pop()
            if u not in seen:
                seen.add(u)
                group.add(u)
                stack.extend(reverse[u])
        internal = sum(v in group for u in group for v in edges[u])
        if internal:
            if internal != len(group):
                raise ValueError("the zero-score graph contains a branching cycle component")
            cycles.append(len(group))
    return sorted(cycles)


def triples(automaton, k, z, length):
    """Three adjacent columns, scaled by denominator(z)^j in column j."""
    z = Fraction(z)
    edges = [[(v, i+j, z.denominator**i*z.numerator**j) for v, i, j in pair]
             for pair in automaton.edges]
    width = k+2
    state = [[0]*width for _ in edges]
    state[automaton.start][0] = 1
    for _ in range(length):
        dest = [[0]*width for _ in edges]
        row = [0]*width
        for counts, pair in zip(state, edges):
            for bit, (v, score, factor) in enumerate(pair):
                if not factor:
                    continue
                for j in range(width-score):
                    val = counts[j]*factor
                    dest[v][j+score] += val
                    if bit:
                        row[j+score] += val
        yield tuple(row[k-1:])
        state = dest


# Polynomials on the nonnegative integers are represented in the binomial basis.
def newton(values):
    row, out = list(values), []
    while row:
        out.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def evaluate(p, x):
    value, binom = 0, 1
    for i, v in enumerate(p):
        value += v*binom
        if i == x:
            break
        binom = binom*(x-i)//(i+1)
    return value


def times(p, q):
    if not p or not q:
        return ()
    return newton(evaluate(p, i)*evaluate(q, i) for i in range(len(p)+len(q)-1))


def sign(n):
    return (n > 0) - (n < 0)


@dataclass(frozen=True)
class Span:
    """A closed integer interval; None denotes an unbounded right end."""
    lo: int
    hi: int | None
    value: int | None


def append(spans, lo, hi, value):
    if hi is not None and lo > hi:
        return
    if spans and spans[-1].value == value and spans[-1].hi == lo-1:
        spans[-1] = Span(spans[-1].lo, hi, value)
    else:
        spans.append(Span(lo, hi, value))


def signs(p):
    """All integer sign intervals, including exact zeros. No floating point."""
    runs = [Span(0, None, 0)]
    # If Delta P is known on an interval, P is monotone there.
    for i in reversed(range(len(p))):
        q, old, runs = p[i:], runs, []
        for lo, hi, direction in ((s.lo, s.hi, s.value) for s in old):
            start = evaluate(q, lo)
            if not direction or lo == hi:
                append(runs, lo, hi, sign(start))
                continue
            if direction*start > 0:
                append(runs, lo, hi, direction)
                continue
            if direction*start == 0:
                first = lo
            else:
                left, right = lo, hi
                if right is None:
                    right = left+1
                    while direction*evaluate(q, right) < 0:
                        right = left+2*(right-left)
                elif direction*evaluate(q, right) < 0:
                    append(runs, lo, hi, -direction)
                    continue
                while left+1 < right:
                    mid = (left+right)//2
                    if direction*evaluate(q, mid) < 0:
                        left = mid
                    else:
                        right = mid
                first = right
            append(runs, lo, first-1, -direction)
            if not evaluate(q, first):
                append(runs, first, first, 0)
                first += 1
            append(runs, first, hi, direction)
    return runs


def intersect(a, b):
    """Intersect two ordered interval partitions of the nonnegative integers."""
    i = j = 0
    while i < len(a) and j < len(b):
        x, y = a[i], b[j]
        lo = max(x.lo, y.lo)
        if x.hi == y.hi:
            hi = x.hi
            i += 1
            j += 1
        elif y.hi is None or (x.hi is not None and x.hi < y.hi):
            hi = x.hi
            i += 1
        else:
            hi = y.hi
            j += 1
        yield lo, hi, x.value, y.value


def gap(k, row):
    a, b, c = row
    return (k+1)*(1-Fraction(a*c, b*b)) if b else None


def leading(p):
    return Fraction(p[-1], factorial(len(p)-1))


@dataclass(frozen=True)
class Minimum:
    # value=None denotes minus infinity, attained=None an unattained infimum.
    value: Fraction | None
    attained: int | None
    progression: int | None = None


def best(choices):
    return min(choices, default=None,
               key=lambda c: (c.value is not None, c.value, c.attained is None,
                              c.attained, c.progression))


@dataclass(frozen=True)
class Tail:
    start: int
    step: int
    columns: tuple
    comparisons: list
    minimum: Minimum | None


@dataclass(frozen=True)
class Analysis:
    prefix: list
    tails: list
    minimum: Minimum | None
    rows_computed: int


def analyze_tail(k, start, step, columns, threshold):
    a, b, c = columns
    if not b:
        return Tail(start, step, columns, [Span(0, None, None)], None)
    num, den = times(a, c), times(b, b)
    level = newton((k+1)*threshold.denominator*(evaluate(den, i)-evaluate(num, i))
                   - threshold.numerator*evaluate(den, i)
                   for i in range(max(len(num), len(den))))
    # Sign of G(i+1)-G(i) where both values are supported.
    change = newton(evaluate(num, i)*evaluate(den, i+1)
                    - evaluate(num, i+1)*evaluate(den, i)
                    for i in range(len(num)+len(den)-1)) if num else ()
    support = signs(b)
    checks = []
    for lo, hi, pos, val in intersect(support, signs(level)):
        if pos < 0:
            raise AssertionError("negative count")
        append(checks, lo, hi, val if pos else None)
    choices = []
    for lo, hi, pos, _ in intersect(support, signs(change)):
        if not pos:
            continue
        for i in ((lo,) if hi is None else (lo, hi)):
            choices.append(Minimum(gap(k, tuple(evaluate(p, i) for p in columns)),
                                   start+i*step))
    if len(num) > len(den):
        limit = None
    elif len(num) < len(den):
        limit = Fraction(k+1)
    else:
        limit = (k+1)*(1-leading(num)/leading(den))
    choices.append(Minimum(limit, None, start))
    return Tail(start, step, columns, checks, best(choices))


def analyze(automaton, k, z=Fraction(1), threshold=Fraction(1)):
    """Partition all n by sign(G-threshold), and compute the exact column infimum."""
    z, threshold = Fraction(z), Fraction(threshold)
    if k < 1 or z < 0:
        raise ValueError("require k>=1 and z>=0")
    cycles = cycle_lengths(automaton)
    prefix_len = (len(automaton.edges)-sum(cycles))*(k+2)
    step = lcm(*cycles)
    order = len(cycles)*(k+2)
    size = prefix_len+step*order
    data = list(triples(automaton, k, z, size))
    prefix, tails, choices = [], [], []
    for n, row in enumerate(data[:prefix_len], 1):
        g = gap(k, row)
        append(prefix, n, n, None if g is None else sign(g-threshold))
        if g is not None:
            choices.append(Minimum(g, n))
    for r in range(step):
        samples = data[prefix_len+r::step]
        polys = tuple(newton(seq) for seq in zip(*samples)) if order else ((),)*3
        tail = analyze_tail(k, prefix_len+r+1, step, polys, threshold)
        tails.append(tail)
        if tail.minimum:
            choices.append(tail.minimum)
    return Analysis(prefix, tails, best(choices), size)


def describe(span, start=0, step=1):
    lo = start+span.lo*step
    hi = None if span.hi is None else start+span.hi*step
    interval = str(lo) if lo == hi else f"{lo}..{hi if hi is not None else 'infinity'}"
    if step != 1 and lo != hi:
        interval += f" step {step}"
    return f"  n={interval}: " + {None: "unsupported", -1: "<", 0: "=", 1: ">"}[span.value]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--base", nargs="+", default=["10"])
    parser.add_argument("--extra", nargs="+", required=True)
    parser.add_argument("--column", type=int, default=1)
    parser.add_argument("--weight", type=Fraction, default=Fraction(1))
    parser.add_argument("--threshold", type=Fraction, default=Fraction(1))
    parser.add_argument("--polynomials", action="store_true")
    args = parser.parse_args()
    try:
        src = Automaton(args.base, args.extra)
        result = analyze(src, args.column, args.weight, args.threshold)
    except ValueError as err:
        parser.error(str(err))
    print(f"Computed {result.rows_computed} rows. Exact comparison of G with {args.threshold}:")
    for s in result.prefix:
        print(describe(s))
    for tail in result.tails:
        if args.polynomials:
            print(f"  Newton coefficients in t, n={tail.start}+{tail.step}*t, "
                  f"each column j scaled by {args.weight.denominator}^j:")
            for j, poly in enumerate(tail.columns, args.column-1):
                print(f"    j={j}: {poly or (0,)}")
        for s in tail.comparisons:
            print(describe(s, tail.start, tail.step))
    val = result.minimum
    if val is None:
        print("This column is never supported.")
    elif val.attained:
        print(f"Minimum {val.value} attained at n={val.attained}.")
    else:
        limit = "-infinity" if val.value is None else val.value
        print(f"Unattained infimum {limit} along n={val.progression}+{result.tails[0].step}*t.")


if __name__ == "__main__":
    main()
