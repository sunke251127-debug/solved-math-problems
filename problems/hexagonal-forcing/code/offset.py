"""Reflected 13-cell extensions at prescribed excess d.

Coordinates only: the Lean proof uses fixed seam matchings, whereas this
checker recomputes a perfect matching independently on the final graph.
Use --blocks EXE to check every saved row with the C++ block algorithm.
"""
import argparse,csv,io,subprocess
from pathlib import Path
from chain import chain,H,unit
from lattice import ROOT,Poset,near,valid,enc

def shape(k,d):
    if not 0 <= d <= k-2:
        raise ValueError('need 0 <= d <= k-2')
    A=chain(k-d)
    x,y=max(A)
    S={(a-x,b-y) for a,b in A}
    Q={(a-2,b+1) for a,b in unit(2)}
    for _ in range(d):
        assert (0,0) in S
        assert all(a+b<=1 and (a+b<0 or (a,b)<=(0,0)) for a,b in S)
        T={(b-2,a-2) for a,b in S}
        assert T.isdisjoint(Q)
        assert {(a,b) for a in T for b in near(a)&Q}=={((-2,-2),(-2,-1))}
        S=T|Q
    assert len(S)==H(k-d)+13*d and valid(S)
    assert all(not near(a)<=S for a in S)
    return S

def record(k,d,exe=None):
    S=shape(k,d)
    P=Poset(S)
    pre=(len(P.g),sum(map(len,P.g.values()))//2,P.n,len(P.sources),len(P.sinks))
    assert pre[-2:]==(k,k+d)
    # No colour exchange: translation alone puts q in [0,120].
    counts=None
    if exe:
        x,y=min(S)
        raw=bytes(i for a,b in sorted(S) for i in (a-x,b-y+128))
        line=subprocess.check_output([str(exe.resolve()),str(len(S)),str(k)],input=raw)
        nums=tuple(map(int,line.split()))
        assert len(nums)==10 and nums[:6]==pre+(k,), (k,d,pre,nums)
        counts=nums[6:8]
    if len(S)<=57:
        dist=P.dist()
        assert min(dist)==k
        check=(sum(dist.values()),dist[k])
        if counts is not None:assert counts==check
        counts=check
    return (k,d,len(S))+pre+(k,)+(counts or ('',''))

HEADER='k,d,h,vertices,edges,blocks,sources,sinks,forcing,maximum_sets,minimum_cost_sets'.split(',')
BOOK=ROOT/'data'/'offset.csv'
def test(exe,write):
    if write and not exe:raise ValueError('--write needs --blocks')
    rows=[record(p+d,d,exe) for p in range(2,15)
          for d in range(1+(120-H(p))//13)]
    assert H(15)>120
    if write:
        s=io.StringIO()
        csv.writer(s,lineterminator='\n').writerows([HEADER,*rows])
        BOOK.write_bytes(s.getvalue().encode('ascii'))
    table=list(csv.reader(BOOK.read_text(encoding='ascii').splitlines()))
    assert table[0]==HEADER and len(rows)==len(table)-1
    for ref,row in zip(table[1:],rows):
        assert all(str(v)==x for x,v in zip(ref,row,strict=True) if v!=''),(ref,row)
    n=sum(t[2]<=57 for t in rows)
    print('Prescribed excess:',len(rows),'pairs through 120 hexagons,',
          n,'full Python spectra,',len(rows) if exe else 0,'C++ checks. PASS')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--blocks',type=Path)
    p.add_argument('--write',action='store_true')
    p.add_argument('--shape',nargs=2,metavar=('K','D'),type=int)
    a=p.parse_args()
    if not __debug__:raise RuntimeError('Use Python with assertions enabled')
    if a.shape:print(enc(shape(*a.shape)))
    else:test(a.blocks,a.write)
