"""Read order-ten incidence keys and stabilizers from the earlier shape archives.

The original per-tree totals are computational evidence. All occupied
keys are proved separately using Lean certificates constructed from the
individual coordinates, independent of how the examples were found.
"""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path

from blockcheck import solve
from catalogue import key, restore
from lattice import Poset
from lattice_types import DATA, motions, classify
from lean_ledgers import groups, grade, PORTS
from trees import canonical, display, name

OUTPUT = DATA / 'books10.json'


def read(X):
    p = Poset(X)
    assert len(p.sources) == len(p.sinks) == 10
    parts = p.other
    sizes = [len(g) for g in parts]
    links = [set().union(*(p.faces[x] for x in g)) for g in parts]
    assert all(PORTS[s] == len(t) for s,t in zip(sizes, links))
    joints = [tuple((j,0) for j,t in enumerate(links) if x in t) for x in p.terminals]
    book = [s for s in joints if len(s)>1]
    assert all(1 <= len(s) <= 3 for s in joints)
    assert sum(len(s)-1 for s in book) == len(parts)-1
    return grade(sizes,book)


def archive(w,b):
    labels = [0 if x==5 else PORTS[x] for x in w]
    order = sorted(range(len(w)),key=labels.__getitem__)
    pat = tuple(labels[i] for i in order)
    edges = tuple(tuple(order.index(i) for i,d in strip) for strip in b)
    y = tuple(sum(d for t in b for j,d in t if j==i) for i in order)
    return name(10,pat), display(canonical(pat,edges,y)), pat


def tables():
    reps,_ = groups()
    cases = {}
    counts = {}
    for k,(w,b) in reps.items():
        label,root,pat = archive(w,b)
        cases[k] = (label,root,pat)
        info = json.loads((DATA/'trees'/(label+'.json')).read_text('utf8'))
        counts[k], = [item['optimal'] for item in info['trees'] if item['root']==root]
    assert len(set(cases.values())) == 32
    assert sum(counts.values()) == 2210800 and all(counts.values())
    return cases,counts


def source(p):
    with gzip.open(p, 'rb') as f:
        h = hashlib.sha256()
        n = 0
        while raw := f.read(168*1024):
            assert len(raw) % 168 == 0
            h.update(raw)
            for i in range(0,len(raw),168):
                n += 1
                yield n,raw[i:i+168]
        doc = json.loads(p.with_name(p.name.split('.')[0]+'.json').read_text('utf8'))
        assert h.hexdigest()==doc['sha256'] and n==doc['total']


def find():
    rows,counts = tables()
    seen = Counter()
    examples = {}
    for p in sorted((DATA/'trees').glob('k10_*.bin.gz')):
        group = p.name.split('.')[0]
        wanted = {k for k,v in rows.items() if v[0]==group}
        initial = len(wanted)
        for n,raw in source(p):
            pts = list(zip(raw[::2],raw[1::2]))
            H = motions(pts)
            nontrivial = len(H)>1
            if not nontrivial and not (wanted and (n<=4 or n%131==0)):
                continue
            mark = read(pts)
            assert rows[mark][0]==group
            sym = classify(motions(restore(raw)))
            if nontrivial:
                assert sym != 'C1'
                seen[mark,sym]+=1
            else:
                wanted.discard(mark)
            examples.setdefault((mark,sym),(n,raw))
        assert not wanted, (group,wanted)
        print(group,initial,'types, symmetric so far',sum(seen.values()),flush=True)
    for k,c in counts.items():
        seen[k,'C1'] = c - sum(t for (s,j),t in seen.items() if s==k)
    assert set(examples)==set(seen) and min(seen.values())>0
    all_counts=Counter()
    for (_,sym),n in seen.items():
        all_counts[sym]+=n
    assert all_counts == Counter(json.loads((DATA/'grid_types.json').read_text('utf8'))['10'])
    return rows,seen,examples

def report(exe):
    rows,seen,examples = find()
    out=[]
    for j,(k,(tag,root,pat)) in enumerate(rows.items(),1):
        matches = {}
        for sym in ('C1','C2-edge','Cs-preserve','Cs-exchange'):
            if (k,sym) not in seen:
                continue
            n,raw=examples[k,sym]
            pts=restore(raw)
            assert key(pts)==raw and read(pts)==k
            stats,=solve(exe,84,10,raw,pat)
            assert stats[3:6]==(10,10,10)
            matches[sym]=dict(count=seen[k,sym],index=n,stats=stats,cells=sorted(pts))
        out.append(dict(index=j,archive=tag,tree=root,signature=k,types=matches))
        print(j,tag,root,{t:r['count'] for t,r in matches.items()},flush=True)
    return dict(k=10,H=84,combinations=len(examples),trees=out)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--blocks',required=True,type=Path)
    p.add_argument('--write',action='store_true')
    opts=p.parse_args()
    assert __debug__
    r=report(opts.blocks.resolve(strict=True))
    text=json.dumps(r,indent=2)+'\n'
    if opts.write:
        OUTPUT.write_text(text,encoding='utf8',newline='\n')
    assert OUTPUT.read_text(encoding='utf8')==text
    print('Combinations',r['combinations'])
