"""Finite middle-column test for unit weight pattern sets (bulk-laws.md).

For a nondegenerate set with all residue classes present, 'balanced' is
equivalent to eventual strict log-concavity on every compact subinterval
of the open density range. The two edges require separate analysis.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product
from math import gcd


@dataclass(frozen=True)
class Decision:
    status: str
    period: int
    residues: tuple[int, ...]
    tested_order: int | None = None
    length: int | None = None


class Model:
    """All length-L suffixes. Patterns may carry nonnegative integer scores."""

    def __init__(self, patterns, scores=None):
        patterns = tuple(patterns)
        if not patterns or not all(w and set(w) <= {"0", "1"} for w in patterns):
            raise ValueError("use nonempty binary patterns")
        if len(patterns) != len(set(patterns)):
            raise ValueError("supply a score instead of repeating a pattern")
        if scores is None:
            scores = [1]*len(patterns)
        marks = tuple(zip(patterns, scores, strict=True))
        if not all(type(a) is int and a >= 0 for _, a in marks):
            raise ValueError("use nonnegative integer scores")
        self.L = max(1, max(map(len, patterns))-1)
        self.N = 1 << self.L
        states = ["".join(w) for w in product("01", repeat=self.L)]

        def step(w):
            return sum(a for p, a in marks if w.endswith(p))

        value = [0]*self.N
        for i, w in enumerate(states):
            value[i] = sum(step(w[:j]) for j in range(1, self.L+1))
        self.initial = value
        self.edges = tuple((i, (2*i+b) % self.N, step(w+str(b)))
                           for i, w in enumerate(states) for b in (0, 1))
        a = self.edges[0][2]
        # The path to x appends its own L digits to the zero state.
        potential = []
        for w in states:
            p = 0
            state = 0
            for bit in w:
                _, state, val = self.edges[2*state+int(bit)]
                p += val-a
            potential.append(p)
        d = gcd(*(c-a+potential[i]-potential[j] for i, j, c in self.edges))
        self.period = d
        if d:
            source = {(v-p) % d for v, p in zip(value, potential)}
            target = {p % d for p in potential[1::2]}
            self.residues = tuple(sorted({(u+v) % d for u in source for v in target}))
        else:
            self.residues = ()
        self.degree = self.N*((self.N-1)*max(c for _, _, c in self.edges)+max(value))

    def row(self, n):
        """Packed base 2^(8*width). Each state has at most 2^(n-L) paths."""
        if n < self.L:
            raise ValueError("row needs at least L bits")
        width = (n+7)//8
        v = [1 << (a*8*width) for a in self.initial]
        shifts = [(i, j, c*8*width) for i, j, c in self.edges]
        for _ in range(n-self.L):
            t = [0]*self.N
            for i, j, b in shifts:
                t[j] += v[i] << b
            v = t
        total = sum(v[1::2])
        data = total.to_bytes((total.bit_length()+7)//8, "little")
        return [int.from_bytes(data[i:i+width], "little") for i in range(0, len(data), width)]

    def decide(self):
        d = self.period
        if not d:
            return Decision("bounded-width", d, ())
        if d == 1:
            return Decision("balanced", 1, self.residues)
        if len(self.residues) != d:
            return Decision("missing", d, self.residues)
        order = 0
        while True:
            n = self.L*(order+2)
            if not divisible(self.row(n), d, order+1):
                return Decision("unbalanced", d, self.residues, order, n)
            if order == self.degree:
                return Decision("balanced", d, self.residues, order, n)
            order = min(self.degree, max(1, order*2))


def divisible(row, d, copies):
    """Repeated division by 1+t+...+t^(d-1), constant term first."""
    if d <= 1 or copies < 0 or not row or row[-1] == 0:
        raise ValueError("nonzero coefficient list, d >= 2 and copies >= 0 required")
    for _ in range(copies):
        qsize = len(row)-d+1
        if qsize <= 0:
            return False
        total = 0
        out = []
        for i, x in enumerate(row):
            a = x-total
            if i >= qsize and a:
                return False
            out.append(a)
            total += a
            if i >= d-1:
                total -= out[i-d+1]
        row = out[:qsize]
    return True


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("patterns", nargs="+", help="binary strings, with no separators")
    parser.add_argument("--scores", type=int, nargs="+", help="one score per pattern")
    args = parser.parse_args()
    verdict = Model(args.patterns, args.scores).decide()
    print(verdict)
