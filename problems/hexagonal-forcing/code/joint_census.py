"""Count joint minimizers and compute their full spectra from cell archives.

The previous per-file minima can exclude a whole file. Use --all to
rerun the block counter even on files that hold no joint minimum.
No assumed joint minimum or spectral formula is needed here.
"""
from pathlib import Path
from collections import Counter, defaultdict
import argparse, csv, gzip, hashlib, json
from blockcheck import parse, solve
from chain import H
from catalogue import key, restore
from lattice import Poset, ROOT, dec
from frontier import spectrum, fields


def early(k):
    folder = ROOT / 'data' / 'optimal'
    with gzip.open(folder / f'spectra{k}.csv.gz', 'rt') as src:
        rows = list(csv.DictReader(src))
    best = min(int(r['maximum_sets']) for r in rows)
    select = defaultdict(dict)
    for r in rows:
        if int(r['maximum_sets']) == best:
            select[r['file']][int(r['row'])] = fields(r['force_counts'])
    for name, need in select.items():
        with gzip.open(folder / name, 'rt') as src:
            for i, line in enumerate(src, 1):
                if i in need:
                    yield name, i, key(dec(line)), best, need[i]


def larger(k, exe, audit_all):
    folder = ROOT / 'data' / 'trees'
    docs = json.loads((folder / f'check{k}.json').read_text(encoding='utf-8'))['files']
    best = min(x['range'][0] for x in docs.values() if x['total'])
    w = 2 * H(k)
    for name, doc in docs.items():
        if not audit_all and doc['range'][0] != best:
            continue
        raw_hash = hashlib.sha256()
        row_hash = hashlib.sha256()
        num, lo = 0, None
        with gzip.open(folder / name, 'rb') as src:
            while raw := src.read(w * 8192):
                raw_hash.update(raw)
                assert len(raw) % w == 0
                for i, row in enumerate(solve(exe, w // 2, k, raw, parse(name.split('.')[0]))):
                    num += 1
                    row_hash.update((' '.join(map(str, row)) + '\n').encode())
                    assert row[5] == k
                    m = row[6]
                    lo = min(lo or m, m)
                    if m == best:
                        yield name, num, raw[w*i:w*(i+1)], best, {k:row[7]}
        assert num == doc['total'] and (lo or 0) == doc['range'][0]
        assert raw_hash.hexdigest() == doc['source_sha256']
        assert row_hash.hexdigest() == doc['row_sha256']
        print('verified', name, num, flush=True)


def census(k, exe, audit_all):
    by = Counter()
    first = {}
    unique = set()
    src = early(k) if k < 9 else larger(k, exe, audit_all)
    for name, i, raw, best, expected in src:
        assert raw not in unique
        unique.add(raw)
        h = spectrum(Poset(restore(raw)))
        assert sum(h.values()) == best and min(h) == k
        assert all(h[j] == v for j, v in expected.items())
        if k < 9:
            assert h == expected
        label = tuple(h.get(t, 0) for t in range(k, max(h)+1))
        by[label] += 1
        first.setdefault(label, [name, i])
    assert by
    size = sum(next(iter(by)))
    out = {'k':k, 'cells':H(k), 'minimum':size, 'joint':len(unique),
           'distributions':[{'coefficients':list(h), 'classes':by[h],
                             'first_row':first[h]} for h in sorted(by)]}
    print(k, size, len(unique), len(by), [(t[0],by[t]) for t in sorted(by)], flush=True)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--blocks', type=Path, required=True, help='executable built from blocks.cpp')
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--all', action='store_true')
    cfg = ap.parse_args()
    data = [census(k, cfg.blocks, cfg.all) for k in range(3, 13)]
    path = ROOT / 'data' / 'joint_census.json'
    if cfg.write:
        path.write_text(json.dumps(data, indent=2)+'\n', encoding='utf-8', newline='\n')
    assert data == json.loads(path.read_text(encoding='utf-8'))


if __name__ == '__main__':
    main()
