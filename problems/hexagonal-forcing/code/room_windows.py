"""Literal recognizer for optimal boards and a streamed audit of the shape archives.

Run with --cells to read a JSON cell list, or with --exe to reproduce the
aggregate table. Input boards for the local test are promised optimal with
order at least two. It does not test that promise.
"""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from catalogue import key, restore
from lattice import dec
from terminal import closed
from lean_room_rays import inertia

DATA = Path(__file__).resolve().parents[1] / 'data'
PAIRS = [
    ([(0,0),(0,1)], [(1,0)]),
    ([(0,0),(0,1),(0,2),(1,-1)], [(0,-1),(1,1)]),
    ([(0,0),(0,1),(1,-1),(1,0)], [(0,-1),(2,-1)]),
    ([(0,0),(0,1),(1,-1),(1,1)], [(0,-1),(0,2)]),
    ([(0,0),(0,1),(0,2),(0,3),(1,-1),(1,3)], [(0,-1),(0,4),(1,1)]),
    ([(0,0),(0,1),(0,2),(1,-1),(1,0),(1,2)], [(0,-1),(0,3),(2,-1)]),
    ([(0,0),(0,1),(1,-3),(1,-1),(2,-3),(2,-2)], [(-1,1),(2,-4),(2,-1)])
]
MARKS = [2,34,16,26,168,94,136]
SPOTS = [0,14,8,18,78,64,70]


def pose(x, y, i, b):
    if b:
        x,y = y,x
    for _ in range(i):
        x,y = -y,x+y
    return x,y


def shift(U, p, q):
    return frozenset((x+p, y+q) for x,y in U)


@lru_cache(None)
def templates():
    out = set()
    for j,(A,B) in enumerate(PAIRS):
        assert (inertia(A),inertia(B)) == (MARKS[j],SPOTS[j])
        assert set(B) <= closed(A)-set(A)
        for i in range(6):
            for b in (False,True):
                X = [pose(x,y,i,b) for x,y in A]
                P = [pose(x,y,i,b) for x,y in B]
                p,q = min(X)
                U = shift(X,-p,-q)
                W = U | shift(P,-p,-q)
                out.add((j, U, W, closed(U)-W))
    assert len(out)==60
    return sorted(out,key=lambda x:(x[0],sorted(x[1]),sorted(x[2])))


def windows(A):
    """Yield (type, room, contacts) using only the occupied hexagon centres."""
    A = frozenset(A)
    for x,y in sorted(A):
        for j,X,W,empty in templates():
            if all((x+a,y+b) in A for a,b in W) and all((x+a,y+b) not in A for a,b in empty):
                yield MARKS[j],shift(X,x,y),shift(W-X,x,y)


def pin_choices(U):
    """All rigid placements allowed by the contact coordinates, ignoring order."""
    P = frozenset(U)
    if not P:
        return set()
    j = next((i for i,m in enumerate(SPOTS) if m==inertia(P)),None)
    if j is None:
        return set()
    X,B = PAIRS[j]
    out = set()
    for i in range(6):
        for b in (False,True):
            S = [pose(x,y,i,b) for x,y in B]
            a,c = S[0]
            for p,q in P:
                if shift(S,p-a,q-c)==P:
                    out.add(shift((pose(x,y,i,b) for x,y in X),p-a,q-c))
    return out


def header():
    a = bytearray([len(templates())])
    for i,*lists in templates():
        a.append(i)
        for pts in lists:
            a.append(len(pts))
            for x,y in sorted(pts):
                a.extend((x+32,y+32))
    return a


def sets(k):
    if k==2:
        z, = [v for v in json.loads((DATA/'joint_gallery.json').read_text('utf8')) if v['k']==2]
        yield 'joint_gallery.json', key(set(map(tuple,z['cells'])))
    elif k<=8:
        info = json.loads((DATA/'optimal'/f'k{k}.json').read_text('utf8'))
        for name,z in sorted(info.items()):
            with gzip.open(DATA/'optimal'/name, 'rb') as f:
                raw = f.read()
            assert hashlib.sha256(raw).hexdigest()==z['text_sha256']
            block = b''.join(key(dec(t)) for t in raw.decode().splitlines() if t.strip())
            assert len(block)==z['number']*2*((35*k-14)//4)
            yield name,block
    else:
        for path in sorted((DATA/'trees').glob(f'k{k}_*.bin.gz')):
            yield path.name,path


def compare(path, program, k, h):
    width = h*2
    digest = hashlib.sha256()
    n = 0
    with tempfile.TemporaryFile() as log:
        with subprocess.Popen([str(program),str(k),str(h)],stdin=subprocess.PIPE,stdout=log) as proc:
            try:
                proc.stdin.write(header())
                if isinstance(path,bytes):
                    proc.stdin.write(path)
                    n = len(path)//width
                else:
                    with gzip.open(path,'rb') as f:
                        while data:=f.read(width*2048):
                            assert len(data)%width==0
                            digest.update(data)
                            proc.stdin.write(data)
                            n += len(data)//width
                proc.stdin.close()
            except BrokenPipeError:
                pass
            assert proc.wait()==0,k
        log.seek(0)
        rows = [list(map(int,line.split())) for line in log]
    if not isinstance(path,bytes):
        meta = json.loads(path.with_name(path.name.split('.')[0]+'.json').read_text('utf8'))
        assert digest.hexdigest()==meta['sha256'] and n==meta['total']
    assert n==sum(r[-2] for r in rows)
    return rows


def witnesses(k,h,sources,first):
    width = 2*h
    for name,path in sources:
        take = sorted((i,profile) for profile,(label,i) in first.items() if label==name)
        if not take:
            continue
        raw = path if isinstance(path,bytes) else None
        f = gzip.open(path,'rb') if raw is None else None
        try:
            for i,p in take:
                base = (i-1)*width
                if f:
                    f.seek(base)
                    data = f.read(width)
                else:
                    data = raw[base:base+width]
                z = list(windows(restore(data)))
                assert sum(len(X) for _,X,_ in z)==len(set.union(set(),*(set(X) for _,X,_ in z)))
                hits = Counter(m for m,_,_ in z)
                assert tuple(hits[m] for m in MARKS)==p and len(z)==2*k
                for m,X,P in z:
                    B = pin_choices(P)
                    assert X in B and len(B)=={1:6,2:2,3:1}[len(P)]
                    assert inertia(X)==m
        finally:
            if f:
                f.close()


def scan(k,exe):
    h = 13 if k==2 else (35*k-14)//4
    sources = list(sets(k))
    totals, first = Counter(), {}
    for name,path in sources:
        for *profile,number,i in compare(path,exe,k,h):
            p = tuple(profile)
            assert sum(p)==2*k and len(p)==7
            if k%4 not in (1,2) or k<5:
                assert not p[1]
            if k%4 not in (1,2) or k<9:
                assert not any(p[4:])
            totals[p] += number
            first.setdefault(p,(name,i))
    witnesses(k,h,sources,first)
    n = sum(totals.values())
    counts = [sum(x*p[i] for p,x in totals.items()) for i in range(7)]
    present = [sum(x for p,x in totals.items() if p[i]) for i in range(7)]
    result = [dict(profile=p,count=totals[p],example=first[p]) for p in sorted(totals)]
    print('k',k,n,'classes',len(result),'profiles',counts,flush=True)
    return dict(k=k,h=h,classes=n,appearances=counts,with_type=present,rows=result)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    which = p.add_mutually_exclusive_group(required=True)
    which.add_argument('--cells',type=Path)
    which.add_argument('--pins',type=Path)
    which.add_argument('--exe',type=Path)
    p.add_argument('--write',action='store_true')
    o = p.parse_args()
    if o.cells or o.pins:
        data = json.loads((o.cells or o.pins).read_text('utf8'))
        A = set(map(tuple,data['cells'] if isinstance(data,dict) else data))
        if o.cells:
            print(json.dumps([dict(mark=m,room=sorted(X),pins=sorted(P)) for m,X,P in windows(A)]))
        else:
            print(json.dumps(sorted(sorted(X) for X in pin_choices(A))))
        return
    result = [scan(k,o.exe.resolve()) for k in range(2,13)]
    assert 1+sum(z['classes'] for z in result)==3127437
    tab = json.dumps(dict(marks=MARKS,pin_marks=SPOTS,records=result),indent=2)+'\n'
    dest = DATA/'room_windows.json'
    if o.write:
        dest.write_text(tab,encoding='utf8',newline='\n')
    else:
        assert dest.read_text(encoding='utf8')==tab


if __name__=='__main__':
    main()
