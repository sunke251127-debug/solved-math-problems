"""Audit all archived order-ten shapes, including stabilizers and one-cell deletions.

The analytic results in CutDetect use terminal incidences. The raw
geometric test below deliberately does not know which cells are terminals.
A match between these two statistics on a finite archive is empirical.
"""
import argparse
from collections import Counter
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

from books10 import archive, read
from catalogue import restore
from lattice import near
from lattice_types import DATA, classify, motions
from lean_ledgers import grade
from lean_sections import atlas

OUTPUT = DATA / 'cuts10.json'
LABELS = ('C1', 'C2-edge', 'Cs-preserve', 'Cs-exchange')
STABLE = (2, 7, 16, 24, 29, 33, 37, 42, 51, 64, 68)


def natural(mark):
    pairs, bit = mark
    k = 0
    for a, d in pairs:
        k = k*256 + 8*a + d
    return 2*k + bit


def raw_counts(points):
    """Delete every possible pin and build the components afresh."""
    A = set(points)
    adj = {p: near(p) & A for p in A}
    counts = Counter()
    for p, nb in adj.items():
        if len(nb) < 2:
            continue
        remain = A-{p}
        while remain:
            todo = [remain.pop()]
            for v in todo:
                for w in adj[v]:
                    if w in remain:
                        remain.remove(w)
                        todo.append(w)
            U = set(todo)
            if any(adj[u] & U == {v} or adj[v] & U == {u} or adj[u] & adj[v] & U
                   for u, v in combinations(nb & U, 2)):
                counts[len(U)] += 1
    return counts


def scanner(path, program, digest):
    with gzip.open(path, 'rb') as source, tempfile.TemporaryFile() as temp:
        with subprocess.Popen([str(program)], stdin=subprocess.PIPE, stdout=temp) as proc:
            try:
                while raw := source.read(168*4096):
                    proc.stdin.write(raw)
                    digest.update(raw)
                proc.stdin.close()
            except BrokenPipeError:
                pass
            assert proc.wait() == 0, path
        temp.seek(0)
        return [list(map(int, line.split())) for line in temp]


def check_witnesses(path, checks):
    with gzip.open(path, 'rb') as source:
        for index, (mark, sym, digits) in sorted(checks.items()):
            source.seek(168*(index-1))
            points = restore(source.read(168))
            assert read(points) == mark
            if sym:
                assert classify(motions(points)) == sym
            if digits:
                c = raw_counts(points)
                for m, count in digits:
                    assert c[m] == count, (index, m, c[m], count)


def distinguish(rows):
    profiles = [r['terminal_sides'] for r in rows]
    qs = set(range(1, 84))
    for r in rows:
        qs -= {m for m, vals in r['geometric'].items() if vals[0] != vals[1]}
    varying = sorted(m for m in qs if len({x.get(m, 0) for x in profiles}) > 1)
    assert tuple(varying) == STABLE
    assert all(r['geometric'].get(m, [0])[0] == r['terminal_sides'].get(m, 0)
               for m in qs for r in rows)
    for n in range(len(varying)+1):
        choices = [list(p) for p in combinations(varying, n)
                   if len({tuple(r.get(m, 0) for m in p) for r in profiles}) == len(rows)]
        if choices:
            assert n == 7 and len(choices) == 4
            return choices
    raise ValueError('Missing distinguishing family')


def report(program):
    books = json.loads((DATA / 'books10.json').read_text('utf8'))['trees']
    table = {}
    for record, (w, b, _, sides) in zip(books, atlas(), strict=True):
        tag, code, _ = archive(w, b)
        mark = grade(w, b)
        assert record['archive'] == tag and record['tree'] == code
        assert record['signature'] == json.loads(json.dumps(mark))
        table[natural(mark)] = (record, mark, Counter(sides))
    assert len(table) == 32
    result, sources = [], []
    for path in sorted((DATA / 'trees').glob('k10_*.bin.gz')):
        tag = path.name.split('.')[0]
        meta = json.loads(path.with_name(tag+'.json').read_text('utf8'))
        digest = hashlib.sha256()
        scan = scanner(path, program, digest)
        total = sum(line[1] for line in scan)
        assert digest.hexdigest() == meta['sha256'] and total == meta['total']
        sources.append(dict(archive=tag, total=total, sha256=digest.hexdigest()))
        checks = {}
        for line in scan:
            assert len(line) == 10+5*84
            key, n = line[:2]
            rec, mark, sides = table.pop(key)
            assert rec['archive'] == tag and n == sum(line[2:6])
            freq = {label: count for label, count in zip(LABELS, line[2:6]) if count}
            assert freq == {k: v['count'] for k, v in rec['types'].items()}
            first = {}
            for label, idx in zip(LABELS, line[6:10]):
                if idx:
                    assert 1 <= idx <= total and idx not in checks
                    if label != 'C1':
                        assert idx == rec['types'][label]['index']
                    checks[idx] = mark, label, []
                    first[label] = idx
            assert first.keys() == freq.keys()
            actual, low, high, first_low, first_high = [
                line[10+84*i:94+84*i] for i in range(5)]
            assert [sides[i] for i in range(84)] == actual
            assert all(low[i] == high[i] == actual[i] for i in STABLE)
            geom = {}
            for m, (a, b, i, j) in enumerate(zip(low, high, first_low, first_high)):
                assert 0 <= a <= b and 1 <= i <= total and 1 <= j <= total
                if not (b or actual[m]):
                    continue
                geom[m] = [a, b, i, j]
                for pos, val in ((i, a), (j, b)):
                    slot = checks.setdefault(pos, (mark, None, []))
                    assert slot[0] == mark
                    slot[2].append((m, val))
            result.append(dict(tree=rec['index'], archive=tag, count=n, frequencies=freq,
                               first=first, terminal_sides=dict(sorted(sides.items())),
                               geometric=geom))
        check_witnesses(path, checks)
        print(tag, total, 'records,', len(checks), 'witnesses', flush=True)
    assert not table and sum(r['count'] for r in result) == 2210800
    result.sort(key=lambda r:r['tree'])
    return dict(archives=sources, stable=list(STABLE), choices=distinguish(result), trees=result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', type=Path, required=True)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert __debug__
    out = report(args.exe.resolve(strict=True))
    text = json.dumps(out, indent=2) + '\n'
    if args.write:
        OUTPUT.write_text(text, encoding='utf8', newline='\n')
    assert OUTPUT.read_text(encoding='utf8') == text
    print('Checked terminal sides, geometry, counts and symmetry classes')
