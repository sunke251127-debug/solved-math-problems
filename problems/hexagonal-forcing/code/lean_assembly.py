"""Finite certificates for the three-piece classification at k=8.
Every accepted attachment is checked once in its own coordinate frame.
"""
import argparse
from functools import cache
from lean_eight import (levels, atlas, tables, orient, marked, near, port, shape_info,
                        SAVED, FOLDER, file_start, end_file, seat, arr, layout)
from lean_join import (tails, bump, turn, extend_rooms, Posts, Hub, front,
                       points, records, transforms, moved)
from lean_spectra import mesh_body, nodes, row
from lean57 import shelling
from lean_banks import opt_order
from state import states
from lattice import canon
from itertools import product
from collections import Counter


def usable_ids(C,s,L):
    return [i for i,X in enumerate(L) if not bump(sorted(set(C)-port(*s)),turn(X,s))]


@cache
def sets():
    return {6:tails(6)[0],8:extend_rooms(shape_info(4,range(8)))[0]}


def arm(k,j,X):
    p=k//2
    sx=2-min(x for x,y in X+list(front))
    sy=2-min(y for x,y in X+list(front))
    shifted={(x+sx,y+sy) for x,y in set(X)|front}
    T=shelling(shifted)
    S=[(x-sx,y-sy) for x,y in T]
    sizes,fields,view=tables(T)
    _,_,m,_,_=sizes
    P,order,_,_=view
    a,=[i for i in P.terminals if {(x+sx,y+sy) for x,y in front}<=P.inter[i]]
    assert a not in P.sources
    i=order.index(a)
    full=(1<<m)-1
    part=full^(1<<i)
    F,U=nodes(*view,choose_order=opt_order)
    G,V=nodes(*view,start=(part,part),choose_order=opt_order)
    assert all(not r for r in F[:p]+G[:p])
    name=f'Arm{k}x{j}'
    text=mesh_body(name,sizes,fields,(sx,sy))
    ref=('add6' if k==6 else 'addP8')+f'row{j}'
    text+=f'def cells : List Pt := {points(S)}\n'
    for label,rs in [('fullTable',U),('fixedTable',V)]:
        text+=f'def {label} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']\n'
    text+=f"""
theorem ready : Limb basePair.toFinset {ref}.toFinset true {p} := by
  apply mesh.limb_check (S:=basePair) (X:={ref}) {i} false order nextStep fullTable fixedTable cells
  · decide
  · unfold Layout.lists
    decide +kernel
  · unfold Layout.Correct
    decide +kernel
  · constructor
    · unfold Mesh.Verified
      decide +kernel
    · unfold QuotientData.Paths
      decide +kernel
    · unfold QuotientData.Project
      decide +kernel
    · unfold QuotientData.Exact
      decide +kernel
  · unfold Matrix.legal
    decide +kernel
  · unfold Links.accounts
    decide +kernel
  · unfold simple
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end {name}
"""
    return text


def arms():
    orient(4,range(8),'P8')
    for n in ['Fixed4A','Fixed4C']:
        del SAVED[n]
    SAVED['FacesP8']=SAVED['FacesP8'].replace('facesFixed4','armFixed4').replace('  rcases hs with \n','').replace(
        '[Fixed4D.sites,List.mem_cons,List.not_mem_nil,or_false]', '[Fixed4D.sites,List.not_mem_nil]')
    for k,L in sets().items():
        used=sorted(set(j for b in ('BC' if k==6 else 'A') for j in usable_ids(Hub,Posts[b],L)))
        print(k,len(used),'distinct wing certificates')
        group=6 if k==6 else 4
        for part,i in enumerate(range(0,len(used),group)):
            name=f'Arms{k}G{part}'
            lines=file_start('LimbCert','Tails6' if k==6 else 'TailsP8')
            lines+=['open Hex.Table Hex.Frontier','attribute [local instance 2500] Hex.Table.bounded',
                    'set_option maxHeartbeats 18000000', 'set_option maxRecDepth 14000','']
            for j in used[i:i+group]:
                lines.append(arm(k,j,L[j]))
            end_file(name,lines)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    arms()
    for name,s in SAVED.items():
        s=s.replace('lean_five.py','lean_assembly.py').replace('lean_join.py','lean_assembly.py')
        path=FOLDER/(name+'.lean')
        if args.write:
            path.write_text(s,encoding='utf-8',newline='\n')
        if path.read_text(encoding='utf-8')!=s:
            raise ValueError(name)
    print('Verified',len(SAVED),'attachment files')


if __name__=='__main__':
    main()
