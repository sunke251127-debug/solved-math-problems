"""All single-arm placements on a 27-cell central patch, including
empty lists when no legal extension of a given socket is possible.
"""
from reef_counts import (at, diagram, entries, bump, port, turn, stock, cache,
                         left_mask, right_mask, w_ids)
from lean_reef_frames import hub, active
from lean_capes import (start, save, check, seat, arr, closed, arm_mark, arm_ref,
                        data, dominoes, front)
from lean_cape_trays import panel
from lean_trio import previous, extra_tip, triples, arms, centres
from lean_cliff_panels import w_key, stamp, combine, mask


def emit(n,out):
    save('lean_reef_panels',n,out)


def group(t,z,k,side):
    return f'ReefPanel{t}c{z}p{k}r{side}'


@cache
def covered():
    I=set(previous())
    for a in (15,17):
        for j in range(len(centres(5 if a==15 else 6))):
            for t in triples(a,j)[3]:
                for i in t[0 if a==15 else 1:]:
                    I.update(arms(a,j,i,'6')[0])
    return I


def left_cert(i):
    if i in previous():
        return arm_mark('6',i)[0]
    if i in covered():
        return extra_tip(i)
    return f'ReefTips{i//6}'


def ends(I):
    todo={}
    for i in sorted(I-covered()):
        todo.setdefault(left_cert(i),[]).append(i)
    for Nm,ids in todo.items():
        out=start('BudMask',*sorted({arm_ref('6',i)[0] for i in ids}))
        for i in ids:
            U=stock('6')[i]
            u,g=data(U)
            slots=dominoes(set(U)|front)
            assert len(slots)==5
            cap=arr(map(seat,slots))
            out += [f'theorem approved6x{i} : EndProof add6row{i} 3 5 := by',
                    f'  apply certified_end (C:={cap}) {arm_ref("6",i)[1]}',
                    f'  · exact from_print (u:={u}) (g:={g}) (by decide +kernel)',
                    '  decide +kernel','']
        emit(Nm,out)


def w_cert(i):
    if i in w_ids():
        return w_key(i)
    return f'ReefLarge{i//5}'


def twins(J):
    from lean_shore_long import name_arm,used30,arm,longarms,header
    U={}
    fresh=sorted(J-set(used30()))
    for p in range(0,len(fresh),3):
        out=header('LongRows','TailsW','ShoreHooks')+['open Shores Rooms','']
        for i in fresh[p:p+3]:
            out.append(arm(3,i,longarms()[i]).replace(f'ReachWx{i}',f'ReefChain35x{i}'))
            form,z=data(stock('W')[i])
            out += [f'theorem stampedWx{i} : Hooks 0 basePair.toFinset addWrow{i}.toFinset :=',
                    f'  from_print (u:={form}) (g:={z}) (by decide +kernel)','']
        emit(f'ReefFresh{p//3}',out)
    for i in sorted(J-set(w_ids())):
        g,h=U.setdefault(w_cert(i),(set(),[]))
        if i in fresh:
            limb=f'ReefChain35x{i}.limb'
            g.add(f'ReefFresh{fresh.index(i)//3}')
        else:
            g.update([name_arm(i)[0],f'ShoreInkWx{used30().index(i)//10}'])
            limb=name_arm(i)[1]
        slots=dominoes(front|set(stock('W')[i]))
        assert len(slots)==7
        h += [f'theorem bud35x{i} : Wren.Stem addWrow{i} :=',
              f'  Wren.stem (C:={arr(map(seat,slots))}) {limb} stampedWx{i} (by decide +kernel)','',
              f'theorem doubleMark{i} : Cliff.Twin addWrow{i} :=',
              f'  Cliff.doubled {stamp(stock("W")[i],24)} bud35x{i} (by decide +kernel)','']
    for n,(g,h) in U.items():
        emit(n,start('CliffTag',*sorted(g))+h)


def small(t,z,k):
    C,S,P=diagram(t,z)
    H=hub(t,z)
    name=group(t,z,k,'6')
    I,X=at(t,z,k,'6')
    _,lines,Y=panel(H+'.shape',C,S[k],name,'6',I)
    assert X==Y
    mods=sorted({left_cert(i) for i in I})
    out=start('Tails6','PierVoid','BudMask','TightMask',H,*mods)+lines[:-2]
    if I and left_mask(X):
        out+=['theorem ink : MarksOnly panes := by',
              '  unfold MarksOnly marksOnly inStrip',
              '  decide +kernel','']
    emit(name,out+[f'end {name}'])


def w_panels(t,z,k):
    C,S,P=diagram(t,z)
    H=hub(t,z)+'.shape'
    s=seat(S[k])
    name=group(t,z,k,'W')
    I,X=at(t,z,k,'W')
    A=[p for p in C if p not in port(*S[k])]
    R=[bump(A,turn(W,S[k])) for W in stock('W')]
    assert set(I)=={i for i,m in enumerate(R) if not m}
    marks=arr(m or f'.save {I.index(i)}' for i,m in enumerate(R))
    if not I:
        out=start('PierVoid','CliffRack',hub(t,z))+[f'namespace {name}',f'def site : Seat := {s}',
              f'theorem denied : Accepts {H} site addW [] :=',
              f'  accepts_of {marks} (by decide +kernel)','',f'end {name}']
        emit(name,out)
        return
    units=[]
    for p in range(0,len(I),22):
        ids=I[p:p+22]
        nm=name+'s'+str(p)
        units.append(nm)
        mods=sorted({w_cert(i) for i in ids})
        out=start('TightMask','CliffRack',hub(t,z),*mods)+[f'namespace {nm}',
              f'def site : Seat := {s}','def panes : List Panel := [',
              '  '+',\n  '.join(f'⟨turned site addWrow{d},{i},{mask(X[i])},{mask(closed(X[i]))}⟩'
                                  for i,d in enumerate(ids,p))+']','']
        out+=['theorem credit : Cliff.Both site panes := by']
        out+=[f'  refine Cliff.Both.add doubleMark{d} ?_' for d in ids]
        out+=['  exact Cliff.Both.nil _','',
              f'theorem checked : Cliff.Side {H} site panes :=',
              '  Cliff.Side.make credit (by decide +kernel)','']
        if right_mask(X):
            out+=['theorem ink : HalosOnly panes := by',
                   '  unfold HalosOnly haloOnly inStrip',
                   '  decide +kernel','']
        out+=[f'end {nm}']
        emit(nm,out)
    out=start(*units)+[f'namespace {name}',f'def site : Seat := {s}',
          'def panes := '+' ++ '.join(n+'.panes' for n in units),'',
          f'theorem grouped : Cliff.Side {H} site panes :=',
          '  '+combine([n+'.checked' for n in units],'Cliff.Side.append'),'',
          f'theorem good : Cliff.Whole {H} site panes := by',
          f'  refine Cliff.Side.all grouped ?_ ?_ {marks} ?_',
          '  all_goals decide +kernel','']
    if right_mask(X):
        out+=['theorem ink : HalosOnly panes :=',
              '  '+combine([n+'.ink' for n in units],'HalosOnly.add'),'']
    emit(name,out+[f'end {name}'])


def positions():
    for t in (12,24):
        for z in range(len(entries(t))):
            P=diagram(t,z)[2]
            for u in sorted({s for s,_ in P}):
                yield t,z,u,'6'
            for v in sorted({s for u,s in P if at(t,z,u,'6')[0]}):
                yield t,z,v,'W'


def main():
    work=list(positions())
    used={l:{i for t,z,k,d in work if d==l for i in at(t,z,k,d)[0]} for l in ('6','W')}
    print('New endpoints:',len(used['6']-covered()),len(used['W']-set(w_ids())))
    ends(used['6'])
    twins(used['W'])
    for t,z,k,d in work:
        (small if d=='6' else w_panels)(t,z,k)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
