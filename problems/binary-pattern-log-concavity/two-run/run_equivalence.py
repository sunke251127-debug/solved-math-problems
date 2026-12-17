"""Recognize a downward two-run law using run thresholds only.

All polynomials are sparse maps (power of x, extra score) -> integer.
See run-criterion.md for the proof and the finite bound on the number
of rises. No word automaton or numerical evaluation is used.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import groupby

from classify_patterns import patterns


@dataclass(frozen=True)
class Result:
    equivalent: bool
    reason: str
    states: int = 0
    rows: int = 0
    # (length, rises, extra score, source minus target)
    witness: tuple | None = None


def runs(w):
    return tuple(len(list(g)) for _, g in groupby(w))


def add_product(out, p, q, shift=0):
    for (i, j), a in p.items():
        if a:
            for (k, l), b in q.items():
                if b:
                    out[i+k, j+l+shift] += a*b


def bernoulli(p, m):
    """Multiply by 1 + x^m (v-1)."""
    out = p.copy()
    for (i, j), a in p.items():
        out[i+m, j] -= a
        out[i+m, j+1] += a
    return out


def intervals(cuts, start=1):
    pts = sorted({start} | {u for u in cuts if u > start})
    for i, a in enumerate(pts):
        law = Counter({(a-start, 0): 1})
        if i+1 < len(pts):
            law[pts[i+1]-start, 0] = -1
        yield a, law


def aggregate(A, B, C):
    """Compute the boundary vector and the joint laws of cell labels."""
    d, e = B
    xcuts, ycuts = {d}, {e}
    for a, b, c in A:
        xcuts.update((b, b+1))
        ycuts.update((a, c))
    for a, v, b, c, _ in C:
        xcuts.update((a, b, b+1))
        ycuts.update((v, v+1, c))

    def outgoing(x, y):
        return (sum(1 << i for i, (a, _, _) in enumerate(A) if y >= a)
                + sum(1 << (len(A)+i) for i, (a, v, _, _, _) in enumerate(C)
                      if x >= a and y == v))

    def incoming(x, y):
        return (sum(1 << i for i, (_, b, c) in enumerate(A) if x == b and y >= c)
                + sum(1 << (len(A)+i) for i, (_, _, b, c, last) in enumerate(C)
                      if (x >= b if last else x == b) and y >= c))

    boundary = defaultdict(Counter)
    for y, prob in intervals(ycuts, 0):
        boundary[outgoing(0, y)].update(prob)
    cell = defaultdict(Counter)
    for x, px in intervals(xcuts):
        for y, py in intervals(ycuts):
            label = outgoing(x, y), incoming(x, y), int(x >= d and y >= e)
            add_product(cell[label], px, py)
    return boundary, cell


def mixed(m, A, B, C):
    boundary, cell = aggregate(A, B, C)
    states = {s for s, _, _ in cell}
    degree = len(states)
    if degree > 1+len(A)+len(C):
        raise ArithmeticError("outgoing-state bound exceeded")

    transitions = {}
    for prev in states | set(boundary):
        dest = defaultdict(Counter)
        for (s, mask, bonus), prob in cell.items():
            delta = bonus + (prev & mask).bit_count()
            for (i, _), a in prob.items():
                dest[s][i, delta] += a
        transitions[prev] = dest

    target = Counter({(0, 0): 1})
    current = boundary
    for q in range(1, degree+2):
        new = defaultdict(Counter)
        for prev, law in current.items():
            for s, v in transitions[prev].items():
                add_product(new[s], law, v)
        current = new
        target = bernoulli(target, m-1 if q == 1 else m-2)
        difference = Counter()
        for law in new.values():
            difference.update(law)
        difference.subtract(target)
        first = min((ij for ij, a in difference.items() if a), default=None)
        if first is not None:
            i, j = first
            return Result(False, "different run polynomial", degree, q,
                          (2*q+i, q, j, difference[first]))
    return Result(True, "all required run polynomials match", degree, degree+1)


def down_equivalent(base, extra, m):
    """Is (N_base, sum N_extra) distributed as (N_base, N_(10^(m-1)))?"""
    if base not in ("01", "10") or m < 3:
        raise ValueError("use 01 or 10 and a target length >= 3")
    extra = patterns(extra)
    pats = sorted(extra, key=lambda w: len(w)+int(w[-1] == "0"))
    h = len(pats)-1
    A, B, C = [], None, []
    for i, w in enumerate(pats):
        last = i == h
        if len(w) != m+i+int(not last) or (w[-1] == "0") != last:
            return Result(False, "length or last-bit condition")
        blocks = runs(w)
        if w[0] == "1" and B is None and len(blocks) == 3-int(last):
            A.append(blocks+(1,) if last else blocks)
        elif base == "01" and w[0] == "0":
            if B is None and not last and len(blocks) == 2:
                B = blocks
            elif B is not None and len(blocks) == 4-int(last):
                C.append(blocks + ((1, True) if last else (False,)))
            else:
                return Result(False, "type order or number of runs")
        else:
            return Result(False, "type order or number of runs")
    if B is None:
        widths = [b for _, b, _ in A[:-1]]
        if len(set(widths)) < h or any(b >= A[-1][1] for b in widths):
            return Result(False, "nonexclusive zero-run lengths")
        if any(a > 1 for a, _, _ in A) and any(c > 1 for _, _, c in A):
            return Result(False, "dependence through a shared one-run")
        return Result(True, "exclusive positions on independent lengths")
    return mixed(m, A, B, C)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--base", choices=("01", "10"), required=True)
    parser.add_argument("--length", type=int, required=True)
    parser.add_argument("--extra", nargs="+", required=True)
    args = parser.parse_args()
    answer = down_equivalent(args.base, args.extra, args.length)
    print("Equivalent" if answer.equivalent else "Different", "-", answer.reason)
    if answer.states:
        print("States:", answer.states, "Run polynomials checked:", answer.rows)
    if answer.witness:
        print("Witness (n, rises, extra, signed count difference):", answer.witness)
