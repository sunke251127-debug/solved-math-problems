"""Independent order-12 census and byte-for-byte comparison with all five Lean catalogues.

Build pendant12.cpp with a C++17 compiler and pass the executable to --exe.
Use --write only to replace data/cuts12.json. Indices into the two compressed
archives are one-based. All finite-library indices in the tables are zero-based.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from catalogue import key, restore
from lean_star12 import family, lib, shape, moments
from lean_centre12 import info, options, swap, closed
from lean_racks12 import plate
from lean_long_frames import mask
from lean_fork_tables import options as forks, grid
from lean_fork_shelves import short, long
from lean_offset_short import orders, panes
from lean_offset_shelves import all_items
from lean_wide_caps import info as ordinary
from lattice_types import DATA, motions, classify

OUT = DATA/'cuts12.json'
SYMMETRIES = ['C1', 'C2-face', 'Cs-preserve', 'Cs-exchange']
FILES = ['k12_F-6-6-6-6.bin.gz', 'k12_F-F-6-6-8.bin.gz']
TYPES = {
    (4, 0, 0, 0, 5): ('star4', 0),
    (2, 0, 1, 1, 18): ('path6', 0),
    (3, 0, 1, 0, 16): ('fork6', 0),
    (1, 1, 1, 1, 18): ('end8', 1),
    (2, 0, 2, 0, 27): ('middle8', 1)
}
STEPS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def slow(data):
    """Direct deletion check for sampled rows. Uses no DFS timestamps."""
    pts = restore(data)
    assert len(pts) == 101 and key(pts) == data
    adj = {p: {(p[0]+a, p[1]+b) for a, b in STEPS} & pts for p in pts}
    sizes = [24, 33, 37, 46]
    counts = [0]*4
    core = set(pts)
    for p in pts:
        if len(adj[p]) < 2:
            continue
        todo = pts-{p}
        while todo:
            seen, front = set(), {next(iter(todo))}
            while front:
                seen.update(front)
                front = set().union(*(adj[u] for u in front)) - seen - {p}
            todo -= seen
            if len(seen) not in sizes:
                continue
            boundary = adj[p] & seen
            if any(adj[u]-{p, v} == set() or (adj[u] & adj[v] & seen)
                   for u in boundary for v in boundary-{u}):
                counts[sizes.index(len(seen))] += 1
                if len(seen) != 33:
                    core -= seen
    return (*counts, len(core), SYMMETRIES.index(classify(motions(pts))))


def enumeration():
    stars = {}
    for i, q in enumerate(family()):
        S = shape(q)
        assert len(set(S)) == 101
        _, mir, half = moments(S)
        assert not mir
        stars[key(S)] = [i, lib(q), half]
    assert len(stars) == 55
    middle = {}
    chart = []
    npos = 0
    for j in range(8):
        C, S = info(j)
        npos += sum(len(plate(j, u)[1]) for u in range(len(S)))
        for u, v in options(j):
            L = plate(j, u)[1]
            R = plate(j, v)[1]
            ex = swap(j, u, v)
            if ex:
                assert len(L) == len(R)
            H = [int(mask(closed(y)), 16) for y in R]
            count = [0]*4
            for a, x in enumerate(L):
                B = int(mask(x), 16)
                for b, y in enumerate(R):
                    if (ex and a > b) or (B & H[b]):
                        continue
                    label = 0
                    if ex and a == b:
                        _, t, flip = ex
                        label = 2+t%2 if flip else 1
                    cells = C+x+y
                    assert len(set(cells)) == len(cells) == 101
                    code = key(cells)
                    assert code not in middle
                    middle[code] = label
                    count[label] += 1
            chart.append([j, u, v, len(L), len(R), ex, count])
    assert len(chart) == 39 and npos == 2121 and len(middle) == 114144
    return stars, middle, chart, npos


def insert(ledger, cells, kind):
    assert len(set(cells)) == len(cells) == 101
    code = key(cells)
    assert code not in ledger
    ledger[code] = kind


def rigid(k):
    """One archive at a time. Use direct adjacency here instead of bit masks."""
    ledger = {}
    offsets = []
    fans = []
    for j in (0, 1, 3):
        C = ordinary(j)[0]
        for u, t in orders(j):
            L, R = panes(j,u), all_items(j,t,k)
            exclude = [set(closed(y)) for y in R]
            before = len(ledger)
            for x in L:
                p = C+x
                for y, halo in zip(R,exclude):
                    if halo.isdisjoint(x):
                        insert(ledger, p+y, 'path6' if k == 6 else 'end8')
            offsets.append([j,u,t,len(L),len(R),len(ledger)-before])
        if k == 6:
            assert C == grid(j)[0]
            for t, u, v in forks(j):
                X, Y, Z = long(j,t)[1], short(j,u)[1], short(j,v)[1]
                ring = [set(closed(y)) for y in Y]
                last = [set(closed(z)) for z in Z]
                before = len(ledger)
                for x in X:
                    for y, around in zip(Y,ring):
                        if around.isdisjoint(x):
                            q = x+y
                            for z, halo in zip(Z,last):
                                if halo.isdisjoint(q):
                                    insert(ledger, C+q+z, 'fork6')
                fans.append([j,t,u,v,len(X),len(Y),len(Z),len(ledger)-before])
    assert len(offsets) == 23 and sum(r[-1] for r in offsets) == (380491 if k == 6 else 265436)
    if k == 6:
        assert len(fans) == 24 and sum(r[-1] for r in fans) == 32110
    return ledger, offsets, fans


def stream(exe, f):
    # A temporary file avoids a stdout pipe deadlock for large archives.
    with tempfile.TemporaryFile() as rows:
        with gzip.open(f, 'rb') as inp, subprocess.Popen(
                [exe], stdin=subprocess.PIPE, stdout=rows) as p:
            shutil.copyfileobj(inp, p.stdin)
            p.stdin.close()
            if p.wait():
                raise RuntimeError(f'{f}: checker exited with {p.returncode}')
        rows.seek(0)
        with gzip.open(f, 'rb') as inp:
            previous = b''
            for index, row in enumerate(rows, 1):
                data = inp.read(202)
                assert len(data) == 202 and previous < data
                previous = data
                result = tuple(map(int, row.split()))
                assert len(result) == 6
                yield index, data, result
            assert inp.read(1) == b''


def check(exe):
    stars, middle, chart, npos = enumeration()
    tally = {s: [0]*4 for s, _ in TYPES.values()}
    hashes = {s: hashlib.sha256() for s in tally}
    first = {}
    archive = {}
    found = []
    sampled = 0
    paths = {}
    for j, name in enumerate(FILES):
        ledger, block, triples = rigid(6 if j == 0 else 8)
        paths['path6' if j == 0 else 'end8'] = block
        if j == 0:
            fans = triples
        digest = hashlib.sha256()
        for i, data, row in stream(exe, DATA/'trees'/name):
            digest.update(data)
            s, file_id = TYPES[row[:5]]
            h = row[5]
            assert file_id == j and 0 <= h < 4
            if (not tally[s][h]) or i%10007 == 0 or s == 'star4':
                assert row == slow(data), (name, i, row)
                sampled += 1
            tally[s][h] += 1
            hashes[s].update(data)
            first.setdefault(s, {}).setdefault(SYMMETRIES[h], i)
            if s == 'star4':
                r, order, sign = stars.pop(data)
                assert sign == h
                found.append([r, order, i, SYMMETRIES[h]])
            elif s == 'middle8':
                assert middle.pop(data) == h
            else:
                assert h == 0 and ledger.pop(data) == s
        assert not ledger
        del ledger
        archive[name] = dict(count=i, raw_sha256=digest.hexdigest())
    assert not stars and not middle
    assert sum(sum(t) for t in tally.values()) == 792236
    assert [sum(t[a] for t in tally.values()) for a in range(4)] == [791416, 489, 73, 258]
    assert [sum(t[a] for *_, t in chart) for a in range(4)] == tally['middle8']
    return dict(order=12, area=101, files=archive, labels=SYMMETRIES,
                summary={s: dict(file=FILES[j], cuts_24_33_37_46_core=row,
                                 counts=tally[s], first=first[s], raw_sha256=hashes[s].hexdigest())
                         for row, (s, j) in TYPES.items()},
                stars=dict(columns=['row', 'arms', 'archive_index', 'type'], rows=sorted(found)),
                middle=dict(placements=npos, columns=['tile', 'u', 'v', 'left', 'right',
                                                     'swap_pose', 'counts'], rows=chart),
                fork6=dict(columns=['tile', 'long', 'short1', 'short2', 'long_size',
                                    'short1_size', 'short2_size', 'count'], rows=fans),
                paths=dict(columns=['tile', 'left', 'right', 'left_size', 'right_size', 'count'],
                           **paths),
                direct_deletion_samples=sampled)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe', type=Path, required=True)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert __debug__
    result = check(args.exe.resolve(strict=True))
    for s, r in result['summary'].items():
        print(s, sum(r['counts']), *r['counts'])
    raw = json.dumps(result, indent=2)+'\n'
    if args.write:
        OUT.write_text(raw, encoding='utf-8', newline='\n')
    assert OUT.read_text(encoding='utf-8') == raw
    print('Exact catalogue match. Sampled rows:', result['direct_deletion_samples'])
