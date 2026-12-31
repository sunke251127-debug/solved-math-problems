"""Build and independently audit one drawing of each of the 49 candidate trees."""
from pathlib import Path
from functools import lru_cache
import argparse
import json
import subprocess
from canopy import compact,orders
from estuary_examples import look,rooted,key,restore
from side_signs import sides
from lean_junctions import digit9,shelling,nodes,tables
from lean_banks import opt_order
from room_seeds import change
from estuary import ports

file=Path(__file__).resolve().parents[1]/'data/canopy_examples.json'


@lru_cache(None)
def boards():
    return json.loads(file.read_text('utf8'))


def placements(V):
    for j in range(6):
        for b in (0,1):
            A=change(V,j,b)
            x,y=map(min,zip(*A))
            B={(u-x+1,v-y+1) for u,v in A}
            a,c=map(max,zip(*B))
            if max(a,c)<32:yield a*c,sorted(B)


def find(w,L):
    T=rooted(w,L)
    for n in (24,96,192):
        V=look(T,n)
        if not V:continue
        U=restore(key(V))
        return min(placements(U))[1]
    raise AssertionError(T)


def prepare(k,r):
    T=shelling(set(map(tuple,r['cells'])))
    assert len(T)==len(r['cells'])==(35*k-14)//4 and all(0<x<32 and 0<y<32 for x,y in T)
    sizes,F,view=tables(T,pack=digit9)
    if 'pivots' not in r:r['pivots']=opt_order(*view)
    assert sorted(r['pivots'])==list(range(sizes[2]))
    bins,dag=nodes(*view,choose_order=lambda *_:r['pivots'])
    assert bins[k] and not any(bins[:k])
    return T,sizes,F,bins,dag


def sweep(exe,search):
    out={}
    for k in orders:
        rows,_=compact(k)
        for i,(w,L,g,v) in enumerate(rows):
            keyname=f'{k}r{i}'
            r={'cells':find(w,L)} if search else boards()[keyname]
            T,sizes,F,bins,dag=prepare(k,r)
            assert sorted(len(U) for _,_,_,U in sides(set(T)))==sorted(v)
            if exe:
                pat=sorted(0 if u==5 else ports[u] for u in w)
                proc=subprocess.run([str(exe.resolve()),str(len(T)),str(k),' '.join(map(str,pat))],
                                    input=key(set(T)),capture_output=True,check=True)
                V,E,m,s,t,b,y,z,o,l=map(int,proc.stdout.split())
                assert V-E+len(T)==1
                assert (V,m,s,t,b,y,z,o,l)==(sizes[1]*2,sizes[2],k,k,k,sum(bins),bins[k],0,0)
            out[keyname]=dict(cells=sorted(T),pivots=r['pivots'],distribution=bins,
                              sizes=sizes,rows=len(dag))
        print(k,len(rows),flush=True)
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exe',type=Path)
    p.add_argument('--find',action='store_true')
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    if a.write and not a.find:p.error('--write requires --find')
    data=sweep(a.exe,a.find)
    text=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n'
    if a.write:file.write_text(text,encoding='utf8',newline='\n')
    assert file.read_text('utf8')==text


if __name__=='__main__':
    main()
