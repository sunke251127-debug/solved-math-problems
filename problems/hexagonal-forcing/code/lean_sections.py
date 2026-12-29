"""Emit the order-ten side-flow atlas and short separating certificates.

The flows and the separation tests are checked again in the Lean kernel.
"""
from collections import Counter, defaultdict
from itertools import combinations

from lean_centre12 import OUTPUT, check
from lean_ledgers import emit, groups, PORTS, seq, vec, word


def certificate(w, book):
    n = len(w)
    edges = defaultdict(list)
    for j, row in enumerate(book, n):
        for i, _ in row:
            edges[i].append(j)
            edges[j].append(i)

    def vol(i, p=-1):
        mass = w[i] + 2*PORTS[w[i]] if i < n else 0
        return mass + sum(vol(j, i) for j in edges[i] if j != p)

    assert vol(0) == 84
    rates, volumes = [], [2] * (20 - len(book))
    for j, row in enumerate(book, n):
        mask = sum(1 << i for i, _ in row)
        flows = [vol(j, i) if i in edges[j] else 0 for i in range(n)]
        rates.append((mask, flows))
        volumes.extend(flows[i]+2 for i, _ in row)
    return rates, volumes


def atlas():
    return [(w, b, *certificate(w, b)) for w, b in groups()[0].values()]


def row(w, b, rates, volumes):
    g = seq(f'({mask},{vec(us)})' for mask, us in rates)
    return f'(({vec(w)},{word(b)}),{g},{vec(volumes)})'


def section(name, imports, body, budget=6000000):
    emit(name, imports, 'namespace Sections\n\n' + body.strip() + '\n\nend Sections', budget)
    OUTPUT[name] = OUTPUT[name].replace('code/lean_ledgers.py', 'code/lean_sections.py')


def separator(entries, tag, ban, n):
    sides = [e[-1] for e in entries]
    counts = [Counter(s) for s in sides]
    values = sorted(set().union(*counts) - set(ban))
    pairs = {}
    for i, j in combinations(range(len(sides)), 2):
        d = sum(1 << t for t, m in enumerate(values) if counts[i][m] != counts[j][m])
        assert d
        pairs.setdefault(d, (sides[i], sides[j]))

    masks = sorted([d for d in pairs if not any(e != d and e&d == e for e in pairs)],
                   key=lambda x:(x.bit_count(),x))

    def write(x):
        return vec(m for i, m in enumerate(values) if x >> i & 1)

    def works(x):
        return all(d & x for d in masks)

    # All selections of cost at most n over the finite alphabet.
    # This loop just finds small witnesses for the formal lower bound,
    # which ranges over all finite subsets of the natural numbers.
    tests = [sum(1 << i for i in t) for k in range(n+1)
             for t in combinations(range(len(values)), k)]
    good = sorted(write(x) for x in tests if works(x))
    bad = [x for x in tests if not works(x)]
    assert len(good) == 4
    clauses = []
    while bad:
        a = max(masks, key=lambda d: sum(not d & x for x in bad))
        bad = [v for v in bad if v & a]
        clauses.append(a)
    for c in clauses[:]:
        if all(works(v) or not all(i & v for i in clauses if i != c) for v in tests):
            clauses.remove(c)

    rows = seq((f'({vec(pairs[d][0])},{vec(pairs[d][1])},{write(d)})'
                for d in clauses), ',\n   ')
    section('Cut' + tag, ['CutSelection'], f"""
namespace {tag}

def choices : Tests := {seq(good)}
def banned : List ℕ := {vec(ban)}
def evidence : List Trial :=
  {rows}

theorem valid : ∀ r ∈ evidence, Sound banned r := by decide +kernel

theorem sufficient : ∀ z ∈ choices, Good {n} banned z := by decide +kernel

theorem complete : ∀ z ∈ search {n} (demands evidence), Found choices z := by
  decide +kernel

theorem optimal : Sharp {n} banned choices := sharp valid complete sufficient

end {tag}
""", 12000000)


def main():
    entries = atlas()
    bs = seq((row(*r) for r in entries), ',\n   ')
    section('CutAtlas', ['CutSnapshot'], f"""
def album : List Capsule :=
  {bs}

theorem album_all : album.map Prod.fst = shelf := by decide +kernel

theorem album_valid : ∀ b ∈ album, Valid b := by decide +kernel

theorem album_nodup : (album.map Prod.fst).Nodup := album_all.symm ▸ distinct_frames
""")
    separator(entries, 'Six', [], 6)
    separator(entries, 'Seven', [20, 46, 55, 59, 72, 81], 7)
    separator(entries, 'Eight', [2], 8)


if __name__ == '__main__':
    check(main)
