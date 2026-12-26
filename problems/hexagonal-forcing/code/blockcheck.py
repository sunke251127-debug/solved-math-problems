"""Check orbit encoding, perfect matchings, the minimum exponent and two
counts by a separate C++ implementation on biconnected components.
The binary files contain exactly h pairs of bytes per orbit as (q,128+r);
the first cell is the origin. Use --cell file.bin.gz --row i to inspect one.
"""
from pathlib import Path
from collections import Counter
from itertools import islice
import argparse,csv,io,json,hashlib,gzip,subprocess,sys
from lattice import ROOT,enc,dec,canon
from catalogue import key,restore
from chain import H,chain

def parse(name):
    return [int(x) if x!='F' else 0 for x in name.split('_')[1].split('-')]

def solve(exe,h,k,chunk,pattern=None):
    args=[str(exe.resolve()),str(h),str(k)]
    if pattern:args.append(' '.join(map(str,pattern)))
    lines=subprocess.check_output(args,input=chunk).splitlines()
    assert len(chunk)==len(lines)*2*h
    for line in lines:
        yield tuple(map(int,line.split()))

def earlier(exe):
    folder=ROOT/'data'/'optimal'
    for k in range(3,9):
        src=folder/f'spectra{k}.csv.gz'
        data=csv.DictReader(io.StringIO(gzip.decompress(src.read_bytes()).decode()))
        expected={}
        for line in data:
            who=line['file'],int(line['row'])
            n=int(line['force_counts'].split()[0].split('=')[1])
            expected[who]=tuple(int(line[c]) for c in ('vertices','edges','scc','sources','sinks',
                                                       'f','maximum_sets'))+(n,0,0)
        seen=0
        for file in sorted(folder.glob(f'k{k}_*.txt.gz')):
            raw=gzip.decompress(file.read_bytes()).decode().splitlines()
            coords=[key(dec(line)) for line in raw if line]
            if not coords:continue
            assert coords==sorted(coords) and len(coords)==len(set(coords))
            pattern=parse(file.name.split('.')[0])
            for i,v in enumerate(solve(exe,H(k),k,b''.join(coords),pattern),1):
                assert v==expected[file.name,i],(k,file.name,i,v,expected[file.name,i])
                seen+=1
        assert seen==len(expected)
        print('earlier',k,seen,'PASS',flush=True)

def inspect(file,row):
    k=int(file.name.split('_')[0][1:]);h=H(k)
    with gzip.open(file,'rb') as src:
        assert row>0
        src.seek(2*h*(row-1))
        x=src.read(h*2)
        assert len(x)==h*2
        return restore(x)

def check(exe,k,file,batch):
    h=H(k)
    name=file.name.split('.')[0]
    doc=json.loads(file.with_name(name+'.json').read_text(encoding='utf8'))
    p=parse(name)
    codehash=hashlib.sha256();result=hashlib.sha256()
    rows=0;totals=0;opt=0;small=large=0;chainid=0;previous=b''
    root=key(chain(k));first={};by=Counter();vert=Counter();scc=Counter()
    atlo=athi=0
    with gzip.open(file,'rb') as src:
        while True:
            raw=src.read(h*2*batch)
            if not raw:break
            assert len(raw)%(h*2)==0
            assert raw[:2*h]>previous
            previous=raw[-2*h:]
            codehash.update(raw)
            for j,y in enumerate(solve(exe,h,k,raw,p)):
                v,e,r,s,t,f,total,n,triples,negative=y
                assert f==s==t==k and v-e+h==1
                result.update((' '.join(map(str,y))+'\n').encode())
                rows+=1;totals+=total;opt+=n
                if not small or total<small:small=total;atlo=rows
                if total>large:large=total;athi=rows
                by[triples,negative]+=1
                first.setdefault((triples,negative),rows)
                vert[v]+=1;scc[r]+=1
                if root==raw[j*2*h:(j+1)*2*h]:
                    assert not chainid
                    chainid=rows
    assert doc['total']==rows and doc['sha256']==codehash.hexdigest()
    out=dict(total=rows,mis_sum=totals,minimum_count_sum=opt,range=[small,large],extreme=[atlo,athi],
             by=[dict(triples=a,negative=b,number=by[a,b],example=first[a,b]) for a,b in sorted(by)],
             vertices=sorted(vert.items()),scc=sorted(scc.items()),chain=chainid,
             source_sha256=codehash.hexdigest(),row_sha256=result.hexdigest())
    print(name,rows,'MIS',small,large,'triples/negative',sorted(by.items()),'PASS',flush=True)
    return out

def verify(exe,k,folder,batch,write):
    inputs=sorted(folder.glob(f'k{k}_*.bin.gz'))
    assert inputs
    docs={p.name:check(exe,k,p,batch) for p in inputs}
    assert sum(int(bool(x['chain'])) for x in docs.values())==1
    c=sum(x['total'] for x in docs.values())
    out=dict(k=k,count=c,files=docs)
    dest=folder/f'check{k}.json'
    text=json.dumps(out,indent=2)+'\n'
    if write:dest.write_text(text,encoding='utf8')
    else:assert text==dest.read_text(encoding='utf8')
    print('blocks',k,c,'PASS',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exe',type=Path)
    p.add_argument('--earlier',action='store_true')
    p.add_argument('--k',type=int,nargs='*')
    p.add_argument('--folder',type=Path,default=ROOT/'data'/'trees')
    p.add_argument('--write',action='store_true')
    p.add_argument('--batch',type=int,default=40000)
    p.add_argument('--cell',type=Path)
    p.add_argument('--row',type=int,default=1)
    a=p.parse_args()
    if a.cell:print(enc(inspect(a.cell,a.row)))
    if a.earlier:earlier(a.exe)
    if a.k:
        for k in a.k:verify(a.exe,k,a.folder,a.batch,a.write)
