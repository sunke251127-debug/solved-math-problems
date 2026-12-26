"""Rebuild and solve every stored optimal system from just its cell coordinates.
Requires a separately compiled code/graphcheck.cpp. The only expected input is
the list of cells of each shape. In particular no proposed matching is trusted.
"""
from lattice import *
from chain import H,chain
import argparse,subprocess,json,gzip,hashlib

def evaluate(exe,raw):
    lines=subprocess.check_output([str(exe.resolve())],input=raw).decode().splitlines()
    for line in lines:
        *numbers,spectrum=line.split(',')
        h,v,e,b,s,t,f,total=map(int,numbers)
        counts={int(i):int(j) for i,j in (pair.split('=') for pair in spectrum.split())}
        assert min(counts)==f and sum(counts.values())==total and v-e+h==1 and v%2==0
        yield (h,v,e,b,s,t,f,total,counts,line)

def verify(exe,k,write):
    folder=ROOT/'data'/'optimal'
    files=sorted(folder.glob(f'k{k}_*.txt.gz'))
    assert files
    header='file,row,h,vertices,edges,scc,sources,sinks,f,maximum_sets,force_counts'
    out=[header];counts=Counter();sizes=Counter();nsets=Counter();seen=set()
    solution=canon(chain(k))
    for p in files:
        raw=gzip.decompress(p.read_bytes())
        coords=[dec(line) for line in raw.decode().splitlines() if line]
        results=list(evaluate(exe,raw))
        assert len(coords)==len(results)
        for j,(S,w) in enumerate(zip(coords,results)):
            h,v,e,b,s,t,f,total,hist,line=w
            key=canon(S)
            assert key not in seen and len(S)==h==H(k) and s==t==f==k
            seen.add(key)
            counts[f]+=1;sizes[v]+=1;nsets[total]+=1
            out.append(f'{p.name},{j+1},'+line)
            if len(results)<=10 or j in {0,len(results)-1}:
                P=Poset(S)
                assert len(P.g)==v and P.n==b and P.dist()==hist
            if key==solution:
                print('chain',k,p.name,j+1,line,flush=True)
        print(p.name,len(results),'PASS',flush=True)
    print('k',k,'counts',counts,'vertices',sorted(sizes.items()),'MIS range',min(nsets),max(nsets),flush=True)
    assert solution in seen
    dest=ROOT/'data'/'optimal'/f'spectra{k}.csv.gz'
    plain=('\n'.join(out)+'\n').encode()
    if write:dest.write_bytes(gzip.compress(plain,mtime=0))
    else:assert gzip.decompress(dest.read_bytes())==plain
    print(dest.name,hashlib.sha256(plain).hexdigest(),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--exe',type=Path,required=True)
    ap.add_argument('--k',type=int,nargs='+',default=[3,4,5,6,7,8])
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    for k in args.k:verify(args.exe,k,args.write)
