"""Local tables and an exact two-moment classification of joint spectra.

For a word d_0,...,d_n with 0 <= sum(d) <= 3, realize the chain by
cells. The transfer below also works for the other embeddings in note 25.
Use --word 0,1,0 to print the spectrum or --write to reproduce the tests.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations
from functools import lru_cache
from pathlib import Path
import argparse, json, math
from lattice import ROOT, Poset, near, valid, enc
from chain import H, unit
from frontier import spectrum
from least import available, compact


def mark(x, ports):
    # 0 inactive blocked, 1 inactive reversible, 2 active
    omit = sum(1 << i for i, s in ports)
    assert omit.bit_count() == len(ports)
    hist = Counter()
    for a, b in x.rows:
        key = tuple(2 if (a >> i & 1) == s else b >> i & 1 for i, s in ports)
        assert all(v != 2 or (b >> i & 1) for v, (i, _) in zip(key, ports))
        hist[key + ((b & ~omit).bit_count(),)] += 1
    return hist


@lru_cache(None)
def matrix(p):
    if p == 2:
        rows = {(0,0): (2,[2,2]), (0,1): (1,[1,1]), (0,2): (1,[2])}
    else:
        u = 2**p
        rows = {(0,0): (p,[u-2, 2*u-2, u+2, 2]),
                (0,1): (p,[u//2, u//2]), (0,2): (p-1,[u//2, u//2])}
    out = Counter()
    for (i,j),(lo,V) in rows.items():
        for a,b in {(i,j),(j,i)}:
            for d,v in enumerate(V):
                out[a,b,d+lo] += v
    return out


def local_checks():
    instances = json.loads((ROOT/'data/least.json').read_text(encoding='utf-8'))['instances']
    audit = []
    for p in range(2,7):
        source = {x.number:x for x in available(2*p if p>2 else 0, p if p>2 else 0)}
        units = instances[str(p)]['attach'] if p>2 else [
            {'unit':next(iter(source)), 'possible':[5,6,9,10]}]
        one = Counter()
        for (a,b,d),v in matrix(p).items():
            one[a,d+int(b!=0)] += v
        single = double = 0
        for item in units:
            x = source[item['unit']]
            src = compact(x)[0]
            if 'terminal_indexes' in item:
                assert list(x.ends) == item['terminal_indexes']
            for mask in item['possible']:
                V = [(v, src>>i & 1) for i,v in enumerate(x.ends) if mask>>i & 1]
                if len(V) == 1:
                    assert mark(x,V) == one
                    single += 1
                else:
                    assert len(V) == 2 and V[0][1] != V[1][1]
                    for L in permutations(V):
                        assert mark(x,L) == matrix(p)
                        double += 1
        audit.append([p,len(units),single,double])
        print('p, shapes, ends, oriented pairs', *audit[-1], flush=True)
    return audit


def cells(word):
    x = y = 0
    S = set()
    for i,t in enumerate(word):
        p = t+3
        if i:
            gap = {(x-5+b,y+1+q) for q,b in unit(2)}
            assert not gap & S and sum(len(near(v)&S) for v in gap) == 1
            S |= gap
        part = {(x+q,y+b) for q,b in unit(p)}
        assert not part & S and sum(len(near(v)&S) for v in part) == int(i!=0)
        S |= part
        x += 3*(p-2)+10
        y -= 2
    assert len(S) == H(4*len(word)-1+sum(word)) and valid(S)
    return S


def totals(n):
    a,b = 64,26880
    for _ in range(n):
        a,b = b,416*b-256*a
    return a


def transfer(word):
    # Currying one glue at a time. Only the two active ports can meet
    # across active states. Both must allow reversal to charge the joint.
    values = Counter()
    for (a,b,k),v in matrix(3+word[0]).items():
        values[b,k+int(a!=0)] += v
    for t in word[1:]:
        for p in (2,3+t):
            nxt = Counter()
            for (c,j),u in values.items():
                for (a,b,k),v in matrix(p).items():
                    if (c==2) == (a==2):
                        nxt[b,j+k+int(c!=0 and a!=0)] += u*v
            values = nxt
    out = Counter()
    for (b,k),v in values.items():
        out[k+int(b!=0)] += v
    n,r = len(word)-1, sum(word)
    assert sum(out.values()) == (1<<r)*totals(n)
    assert min(out) == 4*n+3+r
    return dict(sorted(out.items()))


def moments(hist):
    return tuple(sum(m*(d if i==1 else d*(d-1)) for d,m in hist.items()) for i in (1,2))


def word_reps(n,r):
    for positions in combinations_with_replacement(range(n+1),r):
        L = [0]*(n+1)
        for i in positions:
            L[i] += 1
        if L <= L[::-1]:
            yield tuple(L)


def how_many(n,r):
    # n+1 places, total excess r, modulo reversal
    if n%2 and r%2:
        fixed = 0
    else:
        fixed = math.comb((n+1)//2 + r//2 - int(n%2), r//2)
    return (math.comb(n+r,r)+fixed)//2


def signatures(word):
    n = len(word)-1
    x,f = [1,58],[0,1]
    for _ in range(1,n):
        for L in (x,f):
            L.append(52*L[-1]-4*L[-2])
    flags = [(i,8-(8>>d)) for i,d in enumerate(word) if d]
    v = sum(a*x[i]*x[n-i] for i,a in flags)
    w = sum(a*b*x[i]*8*f[j-i]*x[n-j] for i,a in flags for j,b in flags if i<j)
    return v,w


def check():
    data = {'local':local_checks(), 'words':[], 'long':[]}
    catalog = {c['k']:c for c in json.loads((ROOT/'data/joint_census.json').read_text(encoding='utf-8'))}
    for n in range(1,10):
        base = transfer((0,)*(n+1))
        for r in range(4):
            k = 4*n+3+r
            pref = 2**r * 8**(n+1)
            h0 = {d+r:v*2**r for d,v in base.items()}
            expected = moments(h0)[0]
            rows,full,groups = [], set(), defaultdict(set)
            for L in word_reps(n,r):
                hist = transfer(L)
                if n <= 5:
                    S = cells(L)
                    assert spectrum(Poset(S)) == hist
                full.add(tuple(hist[k+j] for j in range(max(hist)-k+1)))
                i,j = moments(hist)
                v,w = signatures(L)
                assert 8*(expected-i) == pref*v
                groups[i].add(32*j-pref*w)
                rows.append([list(L),i,j])
            assert len(rows) == len(full) == how_many(n,r)
            assert len({(i,j) for L,i,j in rows}) == len(rows)
            assert all(len(y)==1 for y in groups.values())
            if k in catalog:
                assert full == {tuple(row['coefficients']) for row in catalog[k]['distributions']}
            print(k,len(rows),len(groups),flush=True)
            data['words'].append({'k':k,'spectra':len(rows),'first_moments':len(groups),'values':rows})
    for n in (10,15,20,30,50):
        for r in range(4):
            seen = set(map(signatures,word_reps(n,r)))
            assert len(seen)==how_many(n,r)
            data['long'].append([4*n+3+r,len(seen)])
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--word',type=lambda s:tuple(map(int,s.split(','))))
    ap.add_argument('--write',action='store_true')
    cfg = ap.parse_args()
    if cfg.word:
        w = cfg.word
        if min(w)<0 or sum(w)>3 or len(w)<2:
            ap.error("Use at least two entries, each nonnegative, with sum at most 3")
        print(json.dumps({'cells':enc(cells(w)), 'frequencies':transfer(w)}))
        return
    data = check()
    path = ROOT/'data/joint_chain.json'
    if cfg.write:
        path.write_text(json.dumps(data,ensure_ascii=False,separators=(',',':'))+'\n',
                        encoding='utf-8',newline='\n')
    assert data == json.loads(path.read_text(encoding='utf-8'))


if __name__ == '__main__':
    main()
