"""Matching-free side recovery and an independent archive audit.

Use --cells FILE for a JSON array of axial coordinates or {"cells": ...}.
The theorem assumes a hole-free optimum with a perfect matching and k >= 3.
This reader does not test that promise.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from catalogue import restore
from cuts10 import natural
from lattice import near
from room_windows import DATA, header, windows


def sides(A):
    """Reference algorithm. Delete the pin and flood from one terminal cell."""
    A = frozenset(A)
    adj = {p: A & near(p) for p in A}
    used = set()
    for mark, X, pins in windows(A):
        for p in sorted(pins):
            seed = min(X)
            U = {seed}
            todo = [seed]
            while todo:
                q = todo.pop()
                for x in adj[q]:
                    if x != p and x not in U:
                        U.add(x)
                        todo.append(x)
            assert X <= U and p not in U and frozenset(U) not in used
            used.add(frozenset(U))
            yield mark, X, p, frozenset(U)


def record(A):
    rows = []
    for label,X,p,U in sides(A):
        rows.append(dict(inertia=label, terminal=sorted(X), pin=p,
                         size=len(U), cells=sorted(U)))
    return dict(counts=dict(sorted(Counter(r["size"] for r in rows).items())),
                incidences=rows)


def stream(path, exe, expected):
    with gzip.open(path, 'rb') as f, tempfile.TemporaryFile() as out:
        h = sha256()
        with subprocess.Popen([str(exe), 'audit'], stdin=subprocess.PIPE, stdout=out) as p:
            try:
                p.stdin.write(header())
                while b := f.read(168*4096):
                    h.update(b)
                    p.stdin.write(b)
                p.stdin.close()
            except BrokenPipeError:
                pass
            assert p.wait() == 0, path
        assert h.hexdigest() == expected
        out.seek(0)
        return [list(map(int, row.split())) for row in out]


def witnesses(path, requests, exe):
    # Every previously recorded extreme and every symmetry class gets
    # checked without sharing the DFS or the matching with the C++ scan.
    rows = []
    idx = sorted(requests)
    with gzip.open(path, 'rb') as f:
        for j in idx:
            f.seek((j-1)*168)
            rows.append(f.read(168))
            assert len(rows[-1]) == 168
    text = subprocess.run([str(exe), '84'], input=header()+b''.join(rows),
                          stdout=subprocess.PIPE, check=True).stdout
    for j,b,line in zip(idx, rows, text.splitlines(), strict=True):
        cells = list(zip(b[::2], (v-128 for v in b[1::2])))
        reference = sorted((cells.index(min(X)),cells.index(pin),len(U))
                           for _,X,pin,U in sides(restore(b)))
        n,*r = map(int,line.split())
        assert 3*n == len(r) and reference == sorted(zip(r[::3],r[1::3],r[2::3]))
        assert Counter(t[2] for t in reference) == requests[j]


def audit(exe):
    source = json.loads((DATA/'cuts10.json').read_text('utf8'))
    books = json.loads((DATA/'books10.json').read_text('utf8'))['trees']
    old = source['trees']
    by_id = {natural(b['signature']):old[b['index']-1] for b in books}
    assert len(by_id) == len(books) == len(old) == 32
    result, total, incidences, samples = [],0,0,0
    signatures = set()
    for archive in source['archives']:
        name = archive['archive']
        path = DATA/'trees'/(name+'.bin.gz')
        runs = stream(path, exe, archive['sha256'])
        requests = {}
        assert sum(row[1] for row in runs) == archive['total']
        for key,n,first,volume,*row in runs:
            r = by_id.pop(key)
            assert r['archive'] == name and n == r['count']
            assert len(row) == 84 and volume == n*sum(row)
            c = {j:v for j,v in enumerate(row) if v}
            assert c == {int(j):v for j,v in r['terminal_sides'].items()}
            moment = sum(j*j*v for j,v in c.items())
            assert moment not in signatures
            signatures.add(moment)
            for index in [first, *r['first'].values(),
                          *(i for z in r['geometric'].values() for i in z[2:])]:
                assert requests.setdefault(index,c) == c
            total += n
            incidences += volume
            result.append(dict(tree=r['tree'],classes=n,per_drawing=sum(row),
                               incidences=volume,moment=moment,histogram=c))
        witnesses(path, requests, exe)
        samples += len(requests)
        print(name,archive['total'],'drawings,',len(requests),'direct checks',flush=True)
    assert not by_id and total == 2210800 and len(signatures) == 32
    return dict(classes=total,incidences=incidences,direct_checks=samples,
                trees=sorted(result,key=lambda z:z['tree']))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    opt = p.add_mutually_exclusive_group(required=True)
    opt.add_argument('--cells',type=Path)
    opt.add_argument('--exe',type=Path)
    p.add_argument('--write',action='store_true')
    args = p.parse_args()
    if args.cells:
        t = json.loads(args.cells.read_text('utf8'))
        print(json.dumps(record(map(tuple,t['cells'] if isinstance(t,dict) else t)),indent=2))
        return
    assert __debug__
    result = audit(args.exe.resolve(strict=True))
    body = json.dumps(result,indent=2)+'\n'
    dest = DATA/'side_index.json'
    if args.write:
        dest.write_text(body,encoding='utf8',newline='\n')
    assert dest.read_text('utf8') == body
    print(result['classes'],'classes,',result['incidences'],'directed incidences,',
          result['direct_checks'],'reference checks')


if __name__ == '__main__':
    main()
