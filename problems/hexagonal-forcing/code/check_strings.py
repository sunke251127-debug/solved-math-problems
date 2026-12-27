"""Small independent check of the word count using all 12 lattice maps.
This computes examples.  No search output enters the proofs for general n.
"""
import gzip
import json
import math
from collections import Counter
from lattice import ROOT, canon, dec

DATA = ROOT / 'data'
CHECKS = DATA / 'word_counts.json'


def align(cells):
    x, y = max(cells)
    return frozenset((a-x, b-y) for a, b in cells)


def spell(first, steps, n, r):
    if n == 0:
        yield from first[9*r:9*(r+1)]
        return
    for t in range(r+1):
        for small in spell(first, steps, n-1, r-t):
            for block in steps[21*t:21*(t+1)]:
                assert max(small) == (0, 0) and min(block) == (1, 0)
                yield align(small | block)


def run():
    data = json.loads((DATA / 'strings.json').read_text(encoding='utf-8'))
    first, steps = [[frozenset(map(tuple, row)) for row in data[k]] for k in ('first', 'steps')]
    out = []
    for k in range(7, 13):
        n, r = divmod(k-3, 4)
        count = 9*21**n*math.comb(n+r, n)
        groups = Counter()
        seen = set()
        for S in spell(first, steps, n, r):
            assert len(S) == 22+35*n+9*r and S not in seen
            seen.add(S)
            groups[canon(S)] += 1
        assert len(seen) == count and max(groups.values()) <= 2
        if k <= 8:
            rest = set(groups)
            for path in (DATA / 'optimal').glob(f'k{k}_*.txt.gz'):
                with gzip.open(path, 'rt', encoding='ascii') as file:
                    for line in file:
                        if line.strip():
                            rest.discard(canon(dec(line)))
            assert not rest, k
        row = dict(k=k, n=n, r=r, total=count, bound=(count+1)//2,
                   congruence_classes=len(groups), pairs=count-len(groups))
        print(row, flush=True)
        out.append(row)
    return json.dumps(out, indent=2)+'\n'


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    opts = parser.parse_args()
    report = run()
    if opts.write:
        CHECKS.write_text(report, encoding='utf-8', newline='\n')
    if CHECKS.read_text(encoding='utf-8') != report:
        raise ValueError(CHECKS)
