"""Kernel-checkable local bounds for the four 27-cell tails.

For a composed tail the bound 3 splits as 2+1, 0+3 or 1+2.
When no reusable inner cost is available we provide a local elimination
table on the tail itself. Only the oriented tails that fit a centre
need a lower bound.
"""
from lean_cliff_stock import (front, cache, TYPES, cases, group, edges, board,
                              bodies, indices, used, source, start, save, check,
                              item, body, part, tails, seat, pose, points, inverse,
                              all_tails, need, mod, deep_proof, flat_proof, port, TINY)
from lean_nine_centers import mesh_body, intro, row, nodes, opt_order
from lean_wing_caps import shelling, tables


def emit(n,out):
    save("lean_cliff_price",n,out)


def central():
    H,_,C,s,r,k,pr=cases(26)[0]
    cells=shelling({(p+2,q+2) for p,q in C})
    sizes,fields,view=tables(cells)
    P,ids,_,_=view
    J=[]
    out=start("PanelFit")
    out+=['def cliffTiny : List Pt := '+points(TINY),'',
          mesh_body('CliffUnit',sizes,fields,(2,2)),
          'def listed : List Pt := '+points([(x-2,y-2) for x,y in cells]),'']
    out+=intro('listed')
    for a in (s,r):
        i,=[j for j,x in enumerate(ids) if x in P.terminals and
            {(p+2,q+2) for p,q in port(*a)}==P.inter[x]]
        assert (ids[i] in P.sources)==bool(a[1]%2)
        J.append(i)
        out += [f'theorem socket{i} : mesh.Socket (Seat.cap {seat(a)}).toFinset {i} := by',
                f'  apply mesh.socket_at (s:={seat(a)}) geometry.layout',
                '  · decide +kernel','  · decide +kernel',
                '  unfold QuotientData.Hits','  decide +kernel','']
    i,j=J
    m=sizes[2]
    full=(1<<m)-1
    _,rs=nodes(*view,start=(full,full^(1<<i|1<<j)),choose_order=opt_order)
    out += [f'def cert : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','',
            f'theorem center : Central {H}.toFinset (Seat.cap {seat(s)}).toFinset',
            f'    (Seat.cap {seat(r)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(r)} : Seat).2) 0 := by',
            '  rw [show cliffTiny.toFinset=listed.toFinset from same_iff.mp (by decide +kernel)]',
            f'  refine geometry.center (s:={seat(s)}) (t:={seat(r)}) socket{i} socket{j}',
            '    ?_ ?_ ?_ cert ?_ ?_ ?_',
            '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
            '  all_goals decide +kernel','', 'end CliffUnit']
    emit("CliffTiny",out)


@cache
def demand(t):
    return sorted({board(t,p)[0][m][1] for i in used(t) if source(t,i) is not None
                   for p,m in [indices(t)[i]]})


def absent():
    return sorted({w[1] for i in demand(31) for w in [bodies(31)[2][i]]}-set(need(4)))


def extra():
    out=start('LimbCert','Tails4')
    for i in absent():
        text=flat_proof(4,i,all_tails(4)[i])
        out.append(text.replace('addP8row','add4row').replace('Arm4x','CliffArm4x'))
    emit('CliffArm',out)


def leaf(k,i):
    if k==4 and i not in need(4):
        return 'CliffArm',f'CliffArm4x{i}.ready'
    return mod(k,i),f'Arm{k}x{i}.ready'


def fixed(t,i):
    return 'CliffFixed'+str(t)+'b'+str(demand(t).index(i)//14)


def assembled(t):
    groups={}
    for i in demand(t):
        name=fixed(t,i)
        deps,txt=groups.setdefault(name,(set(),[]))
        j,u,f=bodies(t)[2][i]
        H,M,C,s,r,k,pr=cases(t)[j]
        z,cert=leaf(k,u)
        deps.update([M,z,group(t,(i//25)*25)])
        txt+=[f'theorem innerPay{t}b{i} : BodyCost {body(t,i)} 3 := by',
              f'  refine BodyCost.assemble (H:={H}) (s:={seat(s)}) (t:={seat(r)}) (Y:=add{k}row{u})',
              f'    {pr} {cert} (disjoint_by_bits ?_) {pose(inverse(s,f))} ?_ ?_ ?_',
              '  all_goals decide +kernel','']
    for name,(deps,out) in groups.items():
        emit(name,start('RoomBits',*sorted(deps))+out)


@cache
def route(t,c):
    return [i for i in used(t) if (source(t,i) is not None)==c]


def payment(t,i):
    if source(t,i) is None:
        return f'CliffDeep{t}g{route(t,False).index(i)//4}',f'CliffPay{t}x{i}.limb'
    return f'CliffPay{t}g{route(t,True).index(i)//22}',f'outerPay{t}x{i}'


def costs(t):
    groups={}
    for i in used(t):
        p,m=indices(t)[i]
        h,a,X=board(t,p)[0][m]
        name,pf=payment(t,i)
        deps,txt=groups.setdefault(name,(set(),[]))
        deps.add(part(t,p))
        if source(t,i) is None:
            deps.add('LongRows')
            u=deep_proof(2,i,X).replace(f'ReachWx{i}',f'CliffPay{t}x{i}')
            txt.append(u.replace('digit ', 'Hex.Table.digit ').replace(f'addWrow{i}',item(t,i)))
        else:
            deps.update(['UnitLinks','RoomBits',fixed(t,a)])
            txt += [f'theorem {pf} : BranchCredit basePair.toFinset {item(t,i)}.toFinset true 3 :=',
                    f'  innerPay{t}b{a}.install UnitLink{h}.valid (by decide +kernel) (by decide +kernel)','']
    for name,(deps,out) in groups.items():
        emit(name,start(*sorted(deps))+out)


def main():
    central()
    extra()
    for t in TYPES:
        assembled(t)
        costs(t)
        print(t,len(demand(t)),'inside prices,',len(route(t,True)),'composed and',
              len(route(t,False)),'direct prices')


if __name__=="__main__":
    from lean_packets import main as ledgers
    check(ledgers)
