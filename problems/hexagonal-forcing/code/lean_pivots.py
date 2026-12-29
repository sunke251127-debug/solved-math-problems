"""Canonical cores and local pin certificates for optimal systems with
one three-way terminal. Only k=9 is used here. All tests are proved
again by the kernel, including placements with intersecting sockets.
"""
import argparse
from functools import cache
from lean_trines import prows
from lean_wide_caps import (branches, header, end_file, FOLDER, SAVED, front,
    shelling, tables, nodes, opt_order, mesh_body, row)
from lean_wing_caps import port, points, seat
from lattice import walk

OPTIONS=['set_option maxHeartbeats 60000000','set_option maxRecDepth 30000','']


@cache
def info(j):
    room,pair=list(prows())[j]
    core=sorted(room|{(0,0),(-1,0),(0,-1)})
    # Conflict witnesses index the same cell list used by the checked mesh.
    if j in (1,2,3,4):
        core=shelling(set(core))
    return core, [(s.p,s.i) for s in pair], sorted(room)


@cache
def arms():
    return [list(x) for x,*_ in branches()]


def frame_name(j):
    return f'Crown9c{j}'


def arm_name(j):
    return f'Lock9x{j}'


def geometry(name, X):
    sx=2-min(x for x,y in X)
    sy=2-min(y for x,y in X)
    moved={(x+sx,y+sy) for x,y in X}
    T=shelling(moved)
    S=[(x-sx,y-sy) for x,y in T]
    sizes,fields,view=tables(T)
    text=mesh_body(name,sizes,fields,(sx,sy)).replace('digit ', 'Hex.Table.digit ')
    text+=f'def cells : List Pt := {points(S)}\n\n'
    text+="""
private theorem data_ok : mesh.CenterTable cells order nextStep := by
  apply mesh.center_table order nextStep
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
"""
    return text,view,sx,sy


def arm(j):
    name=arm_name(j)
    X=arms()[j]
    text,view,sx,sy=geometry(name,set(X)|front)
    P,order,up,_=view
    m=P.n
    a,=[i for i in P.terminals if {(x+sx,y+sy) for x,y in front}==P.inter[i]]
    i=order.index(a)
    assert not up[i] and len(P.blocks[a])==10
    full=(1<<m)-1
    F,U=nodes(*view,start=(full,full^(1<<i)),choose_order=opt_order)
    assert not any(F[:4]) and F[4]
    ref=f'branchWrow{j}'
    text+=f'def pinTable : List (Row {m}) := [\n  '+',\n  '.join(map(row,U))+']\n'
    text+=f"""
theorem limb : LockedArm basePair.toFinset {ref}.toFinset true 4 := by
  refine data_ok.arm (i:={i}) ?_ ?_ ?_ pinTable ?_ ?_ ?_
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
  · unfold simple
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end {name}
"""
    end_file(name,header('NonaAnchor','TailsW')+OPTIONS+[text])


def core(j):
    C,S,Z=info(j)
    name=frame_name(j)
    if j not in (1,2,3,4):
        out=header('NonaBoard')+OPTIONS
        out += [f'namespace {name}', f'def cells : List Pt := {points(C)}', '', f'end {name}','']
        end_file(name,out)
        return
    text,view,sx,sy=geometry(name,C)
    P,order,up,_=view
    a,={P.block[v] for x,y in Z for v in walk((x+sx,y+sy))}
    i=order.index(a)
    assert not up[i] and P.n==2
    text+=f"""
def room : List Pt := {points(Z)}

theorem fixed : SupportedPivot cells.toFinset room.toFinset true 1 := by
  apply data_ok.pivot (i:={i}) (j:={1-i})
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
  · unfold simple
    decide +kernel
  · decide

theorem center : CrownPin cells room {seat(S[0])} {seat(S[1])} := by
  refine ⟨fixed,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end {name}
"""
    end_file(name,header('NonaBoard')+OPTIONS+[text])


def generate(write):
    for j in range(6):
        core(j)
    for j in range(len(arms())):
        arm(j)
    n=len(arms())
    out=header(*[arm_name(j) for j in range(n)])+OPTIONS
    out+=['theorem all_locks_nine {X : List Pt} (m : X ∈ branchW) :',
          '    LockedArm basePair.toFinset X.toFinset true 4 := by',
          '  simp only [branchW,List.mem_cons,List.not_mem_nil,or_false] at m',
          '  rcases m with '+' | '.join(['rfl']*n)]
    out+=['  · exact '+arm_name(j)+'.limb' for j in range(n)]
    end_file('LocksNine',out)
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_pivots.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(arms()),'arms and 6 central layouts')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
