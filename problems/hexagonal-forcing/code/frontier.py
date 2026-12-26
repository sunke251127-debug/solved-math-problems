"""Exact histogram of forcing costs from one coordinate list.

Only live comparisons to an undecided variable can change an already assigned
variable's flip status. Cache those flags and add a monomial whenever the
remaining influence set shrinks. Python 3.10+, standard library.
"""
from functools import lru_cache
from collections import Counter
from lattice import Poset,dec,enc,ROOT
from chain import chain
from offset import shape
from pathlib import Path
import argparse,csv,gzip,json,subprocess

def spectrum(P,statistics=None):
    # Sort the groups geometrically so a chain is processed from one end.
    order=sorted(range(P.n),key=lambda j:min(P.blocks[j]))
    ind={i:j for j,i in enumerate(order)}
    full=(1<<P.n)-1
    def mask(S):return sum(1<<ind[v] for v in S)
    up=[mask(P.up[i]) for i in order]
    down=[mask(P.down[i]) for i in order]

    @lru_cache(None)
    def influence(A):
        W=t=A
        while t:
            b=t&-t
            i=b.bit_length()-1
            W|=up[i]|down[i]
            t^=b
        return W

    @lru_cache(None)
    def visit(A,F):
        if not A:return ((0,1),)
        assert not A&F and not F&~influence(A)
        i=(A&-A).bit_length()-1
        H=Counter()
        for S in (up[i],down[i]):
            remaining=A&~(1<<i|S)
            U=influence(remaining)
            frozen=F|S
            settled=(influence(A)&~(U|frozen)).bit_count()
            for k,n in visit(remaining,frozen&U):
                H[k+settled]+=n
        return tuple(sorted(H.items()))
    hist=dict(visit(full,0))
    if statistics is not None:
        statistics.update(states=visit.cache_info().currsize,sets=sum(hist.values()))
    visit.cache_clear()
    influence.cache_clear()
    return hist

def fields(text):
    return dict(tuple(map(int,v.split('='))) for v in text.split())

def alternate(p,d):
    # Keep the first p-chain stationary and turn successive added units by 120 degrees.
    from chain import unit
    from lattice import near,valid
    S=chain(p)
    x,y=max(S)
    x-=2
    y+=1
    A=unit(2)
    R={(-a-b,a) for a,b in A}
    for j in range(d):
        x+=4
        y+=1 if j%2 else -5
        Q={(a+x,b+y) for a,b in (A if j%2 else R)}
        assert S.isdisjoint(Q) and sum(len(near(v)&S) for v in Q)==1
        S|=Q
    assert valid(S)
    return S

def exhaustive(exe,coords,rows):
    data=('\n'.join(coords)+'\n').encode('ascii')
    raw=subprocess.check_output([str(exe.resolve())],input=data).decode('ascii').splitlines()
    for row,(ref,z) in zip(raw,rows,strict=True):
        vals=row.split(',')
        assert [int(t) for t in vals[:8]]==[int(ref[k]) for k in
            ('h','vertices','edges','blocks','sources','sinks','forcing','maximum_sets')]
        assert z==fields(vals[-1])

def check_offsets(exe):
    """All d>=0, k>=d+2 with the stated size at most 120."""
    book=ROOT/'data'/'offset.csv'
    with book.open(encoding='ascii') as f:
        cases=list(csv.DictReader(f))
    rows=[]
    cells=[]
    for ref in cases:
        k=int(ref['k'])
        d=int(ref['d'])
        A=shape(k,d)
        cells.append(enc(A))
        stats={}
        hist=spectrum(Poset(A),stats)
        assert min(hist)==k and stats['sets']==int(ref['maximum_sets'])
        assert hist[k]==int(ref['minimum_cost_sets'])
        rows.append(hist)
    saved=json.loads((ROOT/'data'/'offset-spectra.json').read_text(encoding='ascii'))
    for ref,row,hist in zip(cases,saved,rows,strict=True):
        assert (row['k'],row['d'])==(int(ref['k']),int(ref['d']))
        assert hist=={int(k):v for k,v in row['histogram'].items()}
    if exe:exhaustive(exe,cells,zip(cases,rows,strict=True))
    n=sum(sum(row.values()) for row in rows)
    assert (len(rows),n)==(61,3352227076)
    print('Offset spectra:',len(rows),'total assignments',n,
          '(C++ full enumeration)' if exe else '(minima and totals checked)', 'PASS',flush=True)

    other=[]
    alt=[]
    from lattice import canon
    distinct=0
    for ref,z in zip(cases,rows,strict=True):
        k,d=int(ref['k']),int(ref['d'])
        if k>10 or k-d>7:continue
        S=alternate(k-d,d)
        distinct+=canon(S)!=canon(shape(k,d))
        assert spectrum(Poset(S))==z
        alt.append(enc(S))
        other.append((ref,z))
    if exe:exhaustive(exe,alt,other)
    total=sum(sum(z.values()) for _,z in other)
    assert (len(other),total,distinct)==(39,1109172996,25)
    print('Comparison with second layout:',len(other),'pairs,',distinct,
          'noncongruent pairs,',total,'assignments PASS',flush=True)

def check_catalogue():
    loc=ROOT/'data'/'optimal'
    seen=0
    for k in range(3,9):
        with gzip.open(loc/f'spectra{k}.csv.gz','rt',encoding='ascii') as src:
            tab={(t['file'],int(t['row'])):fields(t['force_counts']) for t in csv.DictReader(src)}
        for p in sorted(loc.glob(f'k{k}_*.txt.gz')):
            with gzip.open(p,'rt',encoding='ascii') as f:
                records=f.read().splitlines()
                if records==['']:records=[]
                for i,row in enumerate(records,1):
                    z=spectrum(Poset(dec(row)))
                    assert z==tab.pop((p.name,i)),(p.name,i)
                    seen+=1
        assert not tab
    assert seen==6821
    print('All k=3..8 spectra:',seen,'PASS',flush=True)

def check_chains():
    from polynomial import spectrum as by_formula
    for k in [*range(1,25),30,40,50,60,80,100]:
        assert spectrum(Poset(chain(k)))==by_formula(k),k
    print('30 chain spectra through k=100 PASS',flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    group=p.add_mutually_exclusive_group()
    group.add_argument('--chain',type=int,metavar='K')
    group.add_argument('--offset',type=int,nargs=2,metavar=('K','D'))
    group.add_argument('--cells',type=Path,help='One line of whitespace-separated q:r pairs.')
    p.add_argument('--catalogue',action='store_true')
    p.add_argument('--wide',type=Path,help='Optional path to graphcheck.cpp built with -DWIDE_MASK.')
    a=p.parse_args()
    if not __debug__:p.error('Enable assertions.')
    if a.chain is not None or a.cells or a.offset:
        if a.wide or a.catalogue:p.error('Use verification switches separately from an example.')
        if a.cells:S=dec(a.cells.read_text(encoding='ascii'))
        elif a.offset:S=shape(*a.offset)
        else:S=chain(a.chain)
        P=Poset(S)
        stats={'cells':len(S),'vertices':len(P.g),'blocks':P.n}
        z=spectrum(P,stats)
        print(json.dumps(dict(**stats,f=min(z),histogram=z),indent=2))
    else:
        check_chains()
        check_offsets(a.wide)
        if a.catalogue:check_catalogue()

if __name__=='__main__':main()
