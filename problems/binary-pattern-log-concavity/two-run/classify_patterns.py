"""Exact joint equivalence for literal pattern sets on words ending in 1.

Standard library only. See equivalence.md and pattern-families.md.
"""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction


def patterns(words):
    words = tuple(sorted(words))
    if (not words or len(set(words)) != len(words)
            or any(not w or set(w) - set("01") for w in words)):
        raise ValueError("provide a nonempty set of distinct nonempty binary words")
    return words


class Automaton:
    """Transition labels are the two numbers of newly completed occurrences."""

    def __init__(self, base, extra):
        self.base, self.extra = patterns(base), patterns(extra)
        prefixes = {w[:i] for w in self.base + self.extra for i in range(len(w))}
        by_length = sorted(prefixes, key=lambda p: (-len(p), p))
        index = {w: i for i, w in enumerate(by_length)}
        self.start = index[""]
        self.edges = []
        for u in by_length:
            pair = []
            for bit in "01":
                v = u + bit
                dest = next(index[w] for w in by_length if v.endswith(w))
                pair.append((dest, sum(v.endswith(p) for p in self.base),
                             sum(v.endswith(p) for p in self.extra)))
            self.edges.append(pair)

    def rows(self, length, limit=None):
        """Joint counts for lengths 1,...,length, optionally truncated by total score."""
        state = [Counter() for _ in self.edges]
        state[self.start][0, 0] = 1
        for _ in range(length):
            new = [Counter() for _ in self.edges]
            row = Counter()
            for pair, counts in zip(self.edges, state):
                for bit, (dest, a, b) in enumerate(pair):
                    for (i, j), v in counts.items():
                        if limit is not None and i+j+a+b > limit:
                            continue
                        new[dest][i+a, j+b] += v
                        if bit:
                            row[i+a, j+b] += v
            yield row
            state = new


def mismatch(source, target, joint=True):
    """Return a witness, or None if equality for every length is proved."""
    bound = len(source.edges) + len(target.edges)

    def total(row):
        out = Counter()
        for (i, j), v in row.items():
            out[i+j] += v
        return out

    for n, (a, b) in enumerate(zip(source.rows(bound), target.rows(bound)), 1):
        if not joint:
            a, b = total(a), total(b)
        if a != b:
            key = min(i for i in a.keys() | b.keys() if a[i] != b[i])
            return n, key, a[key], b[key]
    return None


@dataclass(frozen=True)
class Model:
    base: str
    direction: str
    length: int

    def __post_init__(self):
        if (self.base not in ("01", "10") or self.direction not in ("up", "down")
                or self.length < 3):
            raise ValueError("invalid two-run model")

    def representative(self):
        a, b = "01" if self.direction == "up" else "10"
        return Automaton((self.base,), (a+b*(self.length-1),))

    def coordinates(self, k, n):
        """(r,s,N,p,epsilon) as in the table of Theorem A."""
        up = self.direction == "up"
        shift = int(self.base == "10")
        boundary = int(up == bool(shift))
        return k+shift*up, k+shift*(not up), n-boundary, self.length-2, boundary

    def bounds(self, k, z=Fraction(1)):
        """Fixed-column limits of G and G-hat, both strict lower bounds."""
        if k < 1 or not 0 <= z <= 1:
            raise ValueError("require k>=1 and 0<=z<=1")
        z = Fraction(z)
        r, s, _, p, e = self.coordinates(k, 1)
        prev, cur = 1, p+e
        for _ in range(1, r):
            prev, cur = cur, p*cur+z*prev
        det = (-z)**(r-1)*(e*(p+e)-z)
        gamma = 1 + s*det/cur**2
        return Fraction(k+1, s+1)*gamma, gamma

    def cutoff(self, k, z=Fraction(1)):
        """For each scaling return (sharp infimum, one approaching column)."""
        return tuple(min((self.bounds(j, z)[i], j) for j in (k, k+1))
                     for i in range(2))


def candidates(source):
    first = min(len(p)+int(p[-1] == "0") for p in source.extra)
    for a in ("01", "10"):
        for direction, m in (("up", first), ("down", first-1)):
            if m >= 3:
                yield Model(a, direction, m)


def classify(source):
    """All matching models, proved for the whole joint distribution."""
    return [m for m in candidates(source) if mismatch(source, m.representative()) is None]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--base", nargs="+", default=["10"])
    parser.add_argument("--extra", nargs="+", required=True)
    parser.add_argument("--cutoff", type=int, default=1)
    parser.add_argument("--weight", type=Fraction, default=Fraction(1))
    args = parser.parse_args()
    if not 0 <= args.weight <= 1 or args.cutoff < 1:
        parser.error("require cutoff>=1 and 0<=weight<=1")
    try:
        source = Automaton(args.base, args.extra)
    except ValueError as err:
        parser.error(str(err))
    found = False
    for model in candidates(source):
        target = model.representative()
        witness = mismatch(source, target)
        label = f"{model.base} + {model.direction}, m={model.length}"
        if witness is not None:
            n, key, left, right = witness
            print(f"{label}: mismatch at n={n}, counts={key}, {left} vs {right}")
            continue
        found = True
        print(f"{label}: identical joint laws for all n "
              f"(checked {len(source.edges)+len(target.edges)} rows)")
        for scale, (val, j) in zip(("G", "G-hat"), model.cutoff(args.cutoff, args.weight)):
            print(f"  {scale}: sharp infimum {val} approached along k={j}")
    if not found:
        print("No equivalent two-run model of length >=3. No conclusion about log-concavity.")


if __name__ == "__main__":
    main()
