"""Certify all independent one-arm placements for the two equal cuts.

Doubly symmetric frames require a common order on the two lists. The numbering
is only a convenience. Both the coverage and the effect of exchanging arms
are proved in Lean for these particular lists.
"""
from functools import cache
from lean_shores import (pairs6, used6, sets, usable_ids, seat, points, port, base,
                         bump, turn, map_S, stem, arr, arm_ref, header, save, check)
from lean_long_frames import mask
from terminal import closed
from lean_shore_long import pairs30, used30, longarms, name_arm


ROWS=12


def emit(n,out):
    save('lean_shore_trays',n,out)


def start(*names):
    return header(*names)+['open Shores Saddle Saddle.Gauge','',
                           'set_option maxRecDepth 30000','set_option maxHeartbeats 36000000','']


@cache
def lists(a):
    if a==30:
        return 'W','addW',longarms(),used30()
    assert a==6
    return 'P8','addP8',sets()[8],used6()


def frame(a,j):
    if a==30:
        return f'cells4x{j}',f'Docks30c{j}'
    assert a==6
    return base(j), 'Picks'+stem(j)


def tray(a,j,site,C,s,seq):
    name=f'Tray{a}c{j}p{site}'
    label,ref,L,used=lists(a)
    H,mod=frame(a,j)
    R=[p for p in C if p not in port(*s)]
    hit=[bump(R,turn(x,s)) for x in L]
    assert set(seq)=={i for i,r in enumerate(hit) if not r} and len(seq)==len(set(seq))
    X=[turn(L[i],s) for i in seq]
    marks=[r or f'.save {seq.index(i)}' for i,r in enumerate(hit)]
    n=ROWS
    parts=[]
    def source(d):
        return arm_ref(label,d) if a==6 else name_arm(d)
    board,cost,fact=('Board','BoardLimbs','ready') if a==6 else ('DeepBoard','DeepPins','limb')
    for off in range(0,len(seq),n):
        ids=seq[off:off+n]
        pkg=name+'x'+str(off)
        parts.append(pkg)
        imports=set()
        for d in ids:
            imports.add(source(d)[0])
            imports.add(f'ShoreInk{label}x{used.index(d)//10}')
        out=start('ShoreLists',mod,*sorted(imports))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{off+i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[off:off+n]))+']','']
        for prop,tag,arg,index,fn in [
            (cost,fact,' 4','j',lambda d: source(d)[1]),
            ('Lines','stamped','','i',lambda d:f'stamped{label}x{d}')]:
            p=f'{prop}.nil site{arg}'
            for i,d in reversed(list(enumerate(ids,off))):
                x=X[i]
                p=(f'{prop}.add (s:=site) (X:={ref}row{d}) ({index}:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    {fn(d)} (\n    {p})')
            out += [f'theorem {tag} : {prop} site{arg} panes :=','  '+p,'']
        out += [f'theorem board : {board} {H} site 4 {len(X[0])} panes := by',
                f'  refine ⟨?_,{fact}⟩','  unfold Panel.facts Panel.ok','  decide +kernel','',
                f'end {pkg}','']
        emit(pkg,out)
    def combined(v):
        return ('  '+'('*(len(parts)-1)+parts[0]+'.'+v+
                ''.join('.append '+p+'.'+v+')' for p in parts[1:]))
    out=start(*parts)
    out+=[f'namespace {name}',f'def site : Seat := {seat(s)}',
          'def panes := '+' ++ '.join(p+'.panes' for p in parts),'',
          f'def trace : List Mark := {arr(marks)}','',
          f'theorem screen : Accepts {H} site {ref} panes :=',
          '  accepts_of trace (by decide +kernel)','',
          f'theorem board : {board} {H} site 4 {len(X[0])} panes :=',combined('board'),'',
          'theorem stamped : Lines site panes :=',combined('stamped'),'',
          f'theorem verified : Gauge.Tray{a} {H} site panes := by',
          '  refine ⟨?_,board,stamped,⟨?_,?_,fun _ i => (board.basic _ i).2.1⟩,screen⟩',
          '  · decide +kernel','  · decide +kernel','  decide +kernel','',f'end {name}','']
    emit(name,out)
    return name,X,parts


@cache
def trays(a):
    out={}
    distinct={}
    rows=lists(a)[2]
    for n,j,c,s,t,i,b,_,_,GB,_ in (pairs6() if a==6 else pairs30()):
        ids=usable_ids(c,s,rows)
        rhs=usable_ids(c,t,rows)
        if GB:
            goal=[map_S(turn(rows[x],s),GB[0]) for x in ids]
            rhs.sort(key=lambda d:goal.index(set(turn(rows[d],t))))
            assert [set(turn(rows[d],t)) for d in rhs]==goal
        for w,v,h,order in [(0,s,i,ids),(1,t,b,rhs)]:
            key=j,v,tuple(order)
            if key not in distinct:
                suffix=sum(j==r and v==q for r,q,_ in distinct)
                site=str(h)+('b'+str(suffix) if suffix else '')
                distinct[key]=tray(a,j,site,c,v,order)
            out[n,w]=distinct[key]
    print('Tree',a,'lists',len(distinct),'placements',sum(len(p[1]) for p in distinct.values()))
    return out


def main():
    trays(6)
    trays(30)


if __name__=='__main__':
    check(main)
