"""Package the complete finite catalogue with an offline graph viewer.
A breadth-first walk records one bit on the first encounter with a cell.
The display reconstructs the graph, a matching and its SCCs independently.
"""
import sys, gzip, json, csv, argparse
from pathlib import Path
BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/'code'))
from chain import chain,H
from lattice import Poset,dec,canon

ABC='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'
DATA=BASE/'data'
OPT=DATA/'optimal'
DIR=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def pack_shape(S):
    cells=[min(S)];seen=set(cells);bits=[]
    for a,b in cells:
        for u,v in DIR:
            p=(a+u,b+v)
            if p in seen:continue
            seen.add(p)
            bits.append(int(p in S))
            if p in S:cells.append(p)
    assert len(cells)==len(S)
    return ''.join(ABC[sum(v<<i for i,v in enumerate(bits[j:j+6]))] for j in range(0,len(bits),6))
def unpack(s):
    cells=[(0,0)];seen=set(cells)
    it=iter((ABC.index(ch)>>i)&1 for ch in s for i in range(6))
    for a,b in cells:
        for u,v in DIR:
            p=(a+u,b+v)
            if p in seen:continue
            seen.add(p)
            if next(it):cells.append(p)
    assert not any(it)
    m=min(x for x,y in cells);n=min(y for x,y in cells)
    return {(x-m,y-n) for x,y in cells}
def pack(S,typ,f,stats,n,b,rm=None):
    x=min(p[0] for p in S)
    y=min(p[1] for p in S)
    def key(p):return ABC[p[0]-x]+ABC[p[1]-y]
    raw=pack_shape(S)
    assert {(a+x,d+y) for a,d in unpack(raw)}==set(S)
    assert min(stats)==f
    arr=[stats.get(i,0) for i in range(f,max(stats)+1)]
    return [typ,n,b,raw,arr]+([key(rm)] if rm else [])
def catalogue():
    out=[]
    for k in (1,2,3,4,5,6,7,8,0):
        a=[];anchor=0
        if k==0:
            for row in json.loads((DATA/'nine14.json').read_text()):
                rm=row['removable']
                a.append(pack(dec(row['cells']),'14',2,{int(i):n for i,n in row['hist'].items()},
                              row['vertices'],row['blocks'],rm[0] if rm else None))
        elif k<=2:
            P=Poset(chain(k))
            a.append(pack(P.S,'F' if k==2 else '1',k,P.dist(),len(P.g),P.n))
        else:
            tables={}
            start=canon(chain(k))
            with gzip.open(OPT/f'spectra{k}.csv.gz','rt') as f:
                for item in csv.DictReader(f):
                    name=item['file']
                    if name not in tables:
                        tables[name]=gzip.decompress((OPT/name).read_bytes()).decode().splitlines()
                    line=int(item['row'])
                    S=dec(tables[name][line-1])
                    if canon(S)==start:
                        anchor=len(a)
                        # Use the orientation of the paper for the displayed construction.
                        S=chain(k)
                    hist=dict(tuple(map(int,r.split('='))) for r in item['force_counts'].split())
                    assert len(S)==H(k) and sum(hist.values())==int(item['maximum_sets'])
                    typ=name.split('_')[1].split('.')[0]
                    a.append(pack(S,typ,k,hist,int(item['vertices']),int(item['scc'])))
        assert len(a)==[9,1,1,4,8,232,4309,167,2101][k]
        if k:assert canon(unpack(a[anchor][3]))==canon(chain(k))
        out.append(dict(k=k or 2,h=H(k) if k else 14,anchor=anchor,items=a))
    return out

def assemble(groups,records,decoded):
    from polynomial import spectrum
    from outer import build
    for rec in records:
        k=rec['k']
        P=Poset(chain(k))
        kind=next(x['kind'] for x in rec['files'] if x['base']<=rec['anchor']<x['base']+x['size'])
        rec['representative']=pack(P.S,kind,k,spectrum(k),len(P.g),P.n)
        groups.append(rec)
    for k,j in [(9,1),(10,2),(11,1),(12,2)]:
        S=build(k,j)
        P=Poset(S)
        cells=pack_shape(S)
        assert canon(unpack(cells))==canon(S)
        groups.append(dict(k=k,h=len(S),layers=j,anchor=0,items=[['W',len(P.g),P.n,cells,[]]]))
    assert sum(g.get('count',len(g.get('items',[]))) for g in groups)==3127437+9+4
    template=(BASE/'tools'/'atlas.html.in').read_text(encoding='utf8')
    code=(BASE/'tools'/'atlas-logic.js').read_text(encoding='utf8')
    dump=lambda obj:json.dumps(obj,separators=(',',':'))
    return template.replace('/*LOGIC*/',code).replace('/*CATALOGUE*/',dump(groups)).replace('/*PACKED*/',dump(decoded))

if __name__=='__main__':
    from atlas_store import derive,STAMP
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    p.add_argument('--cached',action='store_true',help='Only for preview, after running atlas_store.py')
    opts=p.parse_args()
    if not __debug__:raise SystemExit('Assertions must be enabled.')
    path=BASE/'图册.html'
    if opts.cached and opts.write:
        records,streams=json.loads(STAMP.read_text(encoding='ascii'))
    elif opts.write:
        records,streams=derive()
    else:
        original=path.read_text(encoding='utf8')
        saved=json.loads(original.split('const bank=',1)[1].split(';',1)[0])
        records,streams=derive(reuse=saved)
    groups=catalogue()
    text=assemble(groups,records,streams)
    if opts.write:path.write_text(text,encoding='utf8',newline='\n')
    else:assert original==text
    print('Atlas: 3127437 optimal systems and 13 supplements.',len(text.encode()),'bytes')
