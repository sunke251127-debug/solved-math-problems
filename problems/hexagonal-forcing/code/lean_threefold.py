"""Certify small centres and repeatable arms for the threefold spectrum.

The selected rows are only a source of coordinates. Both their geometry and
the required conditional pin floors are verified by the Lean kernel.
"""
import argparse
import json
from itertools import product
from shape_moments import DATA, archives, moments, symmetries
from lean_wide_caps import (turn, port, longarms, shelling, tables, nodes,
    opt_order, mesh_body, points, row, header, FOLDER)
from lean_wing_caps import seat
from lean_long_caps import longarms as longer

P = ((1,1),0)
PORT = port(*P)
ANGLES = [P, ((-2,1),2), ((1,-2),4)]
SHIFT = (2,11)
OUTPUT = ((3,12),0)
HUB = 'SpinHub'
SIX = 'SpinSix'


def centre(n):
    for tag,i,X in archives(n):
        if moments(X)[1] == (0,0) and 2 in symmetries(X)[0]:
            a = sum(x for x,y in X)
            b = sum(y for x,y in X)
            assert a % len(X) == b % len(X) == 0
            return sorted((x-a//len(X),y-b//len(X)) for x,y in X)
    raise ValueError(n)


def mesh(name,X):
    u = 2-min(x for x,y in X)
    v = 2-min(y for x,y in X)
    T = shelling({(x+u,y+v) for x,y in X})
    C = [(x-u,y-v) for x,y in T]
    sizes,fields,view = tables(T)
    out = header('ArmJoin','TripleFloor','LeadFloor','TollWhole')
    out += ['open ThreeArms\nopen QuotientData (Discounts debit)','set_option maxHeartbeats 85000000',
            'set_option maxRecDepth 32000','',mesh_body(name,sizes,fields,(u,v)),
            f'def cells : List Pt := {points(C)}','',
            """theorem shell : mesh.Correct := by
  unfold Layout.Correct
  decide +kernel

theorem table : mesh.CenterTable cells order nextStep := by
  refine mesh.center_table order nextStep (by decide) ?_ shell ?_ ?_ ?_
  · unfold Layout.lists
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
"""]
    graph,order,up,down = view
    def label(s):
        p = {(x+u,y+v) for x,y in port(*s)}
        i, = [order.index(i) for i in graph.terminals if p<=graph.inter[i]]
        assert not up[i]
        return i
    return out,view,label


def socket(out,j,s,i):
    out += [f'theorem socket{j} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by',
            f'  apply mesh.socket_at (s:={seat(s)}) table.layout',
            '  · decide +kernel','  · decide +kernel','  · unfold QuotientData.Hits',
            '    decide +kernel','']


def floor(out,view,name,d,init=None):
    n=view[0].n
    count,rows=nodes(*view,start=init,choose_order=opt_order)
    assert not any(count[:d])
    out += [f'def {name} : List (Row {n}) := [\n  '+',\n  '.join(map(row,rows))+']','']


def pins(out,view,ids,k,other=()):
    n=view[0].n
    full=(1<<n)-1
    z=full ^ sum(1<<i for i in ids+other)
    lines = ['theorem payment : Discounts order '+str(z)+' (fun g => '+str(k)
             +''.join(f'-debit (g {i})' for i in ids)+') := by','  intro g','  dsimp only']
    for c in product([0,1],repeat=len(ids)):
        key='due'+''.join(map(str,c))
        a=full ^ sum(1<<i for i,t in zip(ids,c) if t)
        floor(out,view,key,k-len(ids)+sum(c),(a,z))
    def split(level,c,pad):
        if level < len(ids):
            lines.append(pad+f'cases g{level} : g {ids[level]} with')
            for b in (0,1):
                lines.append(pad+('| true =>' if b else '| false =>'))
                split(level+1,c+[b],pad+'  ')
            return
        key='due'+''.join(map(str,c))
        quiet=[(i,j) for j,(i,b) in enumerate(zip(ids,c)) if b]
        a=full ^ sum(1<<i for i,j in quiet)
        lines.extend([pad+f'refine ⟨{a},{key},?_,by decide +kernel⟩',pad+'intro v h'])
        options=' ∨ '.join(f'v={i}' for i,j in quiet) or 'False'
        lines.extend([pad+f'have alt : {options} :=',
                      pad+f'  (by decide +kernel : ∀ v : Fin {n}, v ∉ decode {n} {a} → {options}) v h'])
        if not quiet:
            lines.append(pad+'exact alt.elim')
        else:
            lines.append(pad+'rcases alt with '+'|'.join('rfl' for _ in quiet))
            for i,j in quiet:
                lines.append(pad+f'· exact ⟨by unfold simple;decide +kernel,g{j}⟩')
    split(0,[],'  ')
    out += lines+['']
    return z


def start(n):
    name=HUB if n==3 else SIX
    A=centre(n)
    out,view,label=mesh(name,A)
    floor(out,view,'closed',n)
    out += [f'theorem sharp : Optimal cells.toFinset {n} := by',
            '  apply table.optimal_floor (V\':=closed) (by decide)',
            f'  · rw [(main_result.2.2 {n} (by decide)).1]',
            '    decide +kernel','  decide +kernel','',
            'theorem rotation : ThreeArms.turn cells.toFinset=cells.toFinset := by',
            '  unfold ThreeArms.turn','  decide +kernel','']
    if n==3:
        ids=tuple(map(label,ANGLES))
        for j,(s,i) in enumerate(zip(ANGLES,ids)):socket(out,j,s,i)
        z=pins(out,view,ids,n)
        out+=['theorem origin : Centre cells.toFinset := by',
              '  refine ⟨?_,by decide +kernel,rotation,by decide +kernel⟩',
              f'  have h := table.three (k:=3) (z:={z}) socket0 socket1 socket2',
              '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
              '    (apart_check (by decide +kernel)) (apart_check (by decide +kernel))',
              '    (apart_check (by decide +kernel)) (by unfold simple;decide +kernel)',
              '    (by unfold simple;decide +kernel) (by unfold simple;decide +kernel)',
              '    (by decide +kernel) (by decide +kernel) (by decide +kernel) payment']
        for s,t in zip(ANGLES,['port','ThreeArms.turn port','ThreeArms.turn (ThreeArms.turn port)']):
            out+=[f'  rw [show (Seat.cap {seat(s)}).toFinset={t} by decide +kernel] at h']
        out+=['  exact h','']
    return name,out


def arm(i,extra):
    X = turn((longer(4) if extra else longarms())[i],P)
    assert len(X)==35+9*extra and set(X).isdisjoint(PORT)
    name = 'SpinEnd'+str(i) if extra else 'SpinStep'+str(i)
    out,view,label = mesh(name,set(X)|PORT)
    u = label(P)
    k = 4+extra
    m = view[0].n
    full = (1<<m)-1
    floor(out,view,'branchTable',k,(full,full^(1<<u)))
    out += [f'def side : List Pt := {points(X)}','',
            f'theorem seed : Branch side.toFinset 1 {extra} := by',
            '  refine ⟨?_,by decide +kernel,by unfold confined;decide +kernel⟩',
            f'  have w := mesh.credit_check (k:={k}) (S:=Seat.cap {seat(P)}) (X:=side)',
            f'    {u} false order nextStep branchTable cells (by decide) table.layout',
            '    shell table.good table.law table.paths (by unfold simple;decide +kernel)',
            '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            f'  rw [show (Seat.cap {seat(P)}).toFinset=port by decide +kernel] at w',
            '  exact w','']
    if not extra:
        assert port(*OUTPUT)<=set(X)
        j=label(OUTPUT)
        socket(out,0,OUTPUT,j)
        z=pins(out,view,(j,),4,(u,))
        out += [f'theorem step : Block side.toFinset {SHIFT} := by',
                '  refine ⟨?_,seed.span,seed.near,by decide,by decide +kernel⟩',
                f'  rw [show rise {SHIFT} port=(Seat.cap {seat(OUTPUT)}).toFinset by decide +kernel]',
                f'  refine table.renewal (i:={u}) (z:={z}) socket0 (by decide +kernel)',
                '    (by decide +kernel) (by decide +kernel) ?_ ?_ (by unfold simple;decide +kernel)',
                '    (by unfold simple;decide +kernel) (by decide) (by decide) (by decide) payment',
                '  · unfold Apart','    decide +kernel',
                '  have h : ∀ p ∈ port, ∀ d : I, mesh.block (corner p d)='+str(u)+' := by decide +kernel',
                '  intro v a','  obtain ⟨p,b,c⟩ := mem_verts.mp a',
                '  obtain ⟨q,rfl⟩ := mem_corners.mp c','  exact h p b q','']
    return name,out


def generate(write):
    parts = dict(centre=centre(3), single=centre(6), offset=SHIFT,
                 step=turn(longarms()[98],P), last=turn(longer(4)[86],P))
    file = DATA/'threefold.json'
    data = json.dumps(parts,separators=(',',':'),sort_keys=True)+'\n'
    if write:
        file.write_text(data,encoding='ascii',newline='\n')
    assert file.read_text(encoding='ascii')==data
    for name,out in (start(3),start(6),arm(98,0),arm(86,1)):
        path=FOLDER/'twelve'/(name+'.lean')
        code='\n'.join(out+['end '+name,'','end Hex.Honey.Grow',''])
        code=code.replace('code/lean_five.py','code/lean_threefold.py')
        if write:
            path.write_text(code,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==code,name
        print('Verified',name)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    generate(ap.parse_args().write)
