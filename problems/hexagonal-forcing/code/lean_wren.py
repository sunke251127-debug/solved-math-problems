"""Two charged posts on an eight-port centre, shared by trees 10 and 19.
Only the new local tests and fixed-cost bounds need to be reconstructed.
"""
from functools import cache
from itertools import permutations
from nine_frames import centres, stock, turn
from nine_frames import port, bump, match, usable_ids, seats, tables, transforms
from lean_nine_centers import obstructions, supports, row, tag_list, port_list, seat, arr, pose, nodes, opt_order
from lean_capes import start, save, check, points, closed, dominoes, front, arm_ref, data
from lean_cape_pages import combine
from lean_long_frames import mask


def emit(n,out):
    save('lean_wren',n,out)


def base(j):
    return f'cells8x{j}'


def hub(j):
    return f'WrenHub{j}'


def mesh(j):
    return f'NineBaseES{j}'


def credit(j,u,v):
    return f'WrenFee{j}x{u}y{v}'


@cache
def spec(j):
    C=centres(8)[j]
    place,states=seats(C,4)
    S=[s for s,_,_ in place]
    G=list(transforms(C,set(C)))
    P=[]
    for u,v in permutations(range(len(S)),2):
        if any(pin.bit_count()<4 for _,pin in states):
            continue
        if not any(match(S[u],S[x],g) and match(S[v],S[y],g) for g in G for x,y in P):
            P.append((u,v))
    ports,tags=obstructions(C,S,4,0)
    return C,S,G,P,ports,tags


def center(j):
    H=base(j)
    C,S,G,pairs,ports,tags=spec(j)
    sizes,_,view=tables(C)
    m=sizes[2]
    M=mesh(j)
    out=start('WrenTip','ReedVenue',M)
    var='x' if S else '_x'
    out+=[f'namespace {hub(j)}',
          f'open {M} (order mesh shell geometry)','',tag_list(tags),port_list(m,ports),
          f'def place ({var} : Fin {m}) : Seat := '+
          ''.join(f'if x.val={i} then {seat(s)} else ' for (i,d),s in zip(ports,S))+'((0,0),0)',
          'def choices : List (Seat × Seat) := '+arr('('+seat(S[u])+','+seat(S[v])+')' for u,v in pairs),
          'def motions : List Pose := '+arr(map(pose,G)),'',
          'theorem pruning : Pruned order (depth 4 0) tags posts := by',
          '  refine ⟨geometry.law,?_,?_⟩','  · decide +kernel','  · unfold sweep','    decide +kernel','',
          f'theorem placed : ∀ x ∈ posts, SeatsAt {H} mesh.block [x] [place x.1] := by',
          '  unfold SeatsAt','  decide +kernel','',
          f'theorem verified : PairDesk {H} false 4 0 tags posts place choices motions := by',
          *supports(S,pairs,C,'false'),'',
          'theorem desk {S Z : Stock}',
          f'    (z : ∀ p ∈ choices, JoinsAt Z {H} p.1 p.2 S addW) :',
          f'    Books.Reed.Venue S addW Z 4 0 {H} :=',
          '  Books.Reed.venue_works (by simp) (geometry.identify (by decide) shell)',
          '    pruning placed verified z','',
          f'theorem turns : AllTurns {H} motions := by','  apply all_turns (by decide +kernel)',
          '  unfold Survey','  decide +kernel','']
    if pairs:
        tips=dominoes(C)
        assert len(tips)==8 and set(S)<=set(tips)
        out+=['def sites : List Seat := '+arr(map(seat,tips)),'',
              f'theorem buds : Buds {H} {H}.toFinset 8 sites := by decide +kernel','']
    for u in sorted({i for p in pairs for i in p}):
        i=ports[u][0]
        s=S[u]
        out += [f'theorem ready{u} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by',
                f'  apply mesh.socket_at (s:={seat(s)}) geometry.layout',
                '  · decide +kernel','  · decide +kernel','  unfold QuotientData.Hits','  decide +kernel','']
    emit(hub(j),out+['end '+hub(j)])
    for u,v in pairs:
        name=credit(j,u,v)
        i=ports[u][0]
        r=ports[v][0]
        s,t=seat(S[u]),seat(S[v])
        full=(1<<m)-1
        z=full^(1<<i | 1<<r)
        out=start(hub(j))+['namespace '+name,f'open {hub(j)}','']
        for title,w,d in [('lo',full,2),('first',full^(1<<i),3),('last',full^(1<<r),3),('hi',z,4)]:
            bins,rs=nodes(*view,start=(w,z),choose_order=opt_order)
            assert not any(bins[:d]),(j,u,v,title,bins)
            out += [f'def {title} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        out += [f'theorem price : Credit {H}.toFinset (Seat.cap {s}).toFinset (Seat.cap {t}).toFinset',
                f'    (tint ({s} : Seat).2) (tint ({t} : Seat).2) 4 := by',
                f'  refine {M}.geometry.four (s:={s}) (t:={t}) (Y:=first) (Z:=last)',
                f'    ready{u} ready{v} ?_ ?_ ?_ lo hi ?_ ?_ ?_ ?_ ?_ ?_',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  all_goals decide +kernel','',f'end {name}']
        emit(name,out)


def hubs():
    for j in range(len(centres(8))):
        center(j)


from lean_nine_arms import extra,deep_proof
from lean_shore_long import name_arm,used30
from lean_trio import triples,arms,short_label,spot


@cache
def at(j,k,l):
    C,S,*_=spec(j)
    U=stock(l)
    ids=list(usable_ids(C,S[k],U))
    assert ids
    return ids,[turn(U[i],S[k]) for i in ids]


@cache
def wanted(l):
    s=1 if l=='W' else 0
    return sorted({i for j in range(len(centres(8))) for p in spec(j)[3]
                   for i in at(j,p[s],l)[0]})


@cache
def prior(l):
    return {i for j in range(len(centres(6))) for x,_,_ in triples(17,j)[3]
            for i in arms(17,j,x,l)[0]}


def receipt(l,i):
    if l=='W':
        return f'WrenBud{wanted(l).index(i)//5}',f'bud35x{i}'
    if i in prior(l):
        return short_label(l,i)
    return f'WrenTip{l}x{i//6}',f'fresh{l}x{i}'


@cache
def new(l):
    return sorted(set(wanted(l))-set(extra(l)))


def charge(l,i):
    if i in new(l):
        return f'WrenDeep{l}x{new(l).index(i)//4}',f'WrenEnd{l}x{i}.limb'
    return arm_ref(l,i)


def fresh(l):
    grouped={}
    for i in new(l):
        n,_=charge(l,i)
        t=deep_proof(1,i,stock(l)[i]).replace(f'ReachWx{i}',f'WrenEnd{l}x{i}').replace('addWrow',f'add{l}row')
        grouped.setdefault(n,[x for x in start('LongRows','Tails'+l) if not x.startswith('open Charge')]).append(t)
    for n,out in grouped.items():
        emit(n,out)


def extras(l):
    todo={}
    for i in wanted(l):
        if l!='W' and i in prior(l):
            continue
        todo.setdefault(receipt(l,i)[0],[]).append(i)
    for Nm,ids in todo.items():
        if l=='W':
            out=start('WrenTip',*sorted({name_arm(i)[0] for i in ids}|
                {f'ShoreInkWx{used30().index(i)//10}' for i in ids}))+['open Saddle.Gauge.Wren','']
            for i in ids:
                slots=dominoes(front|set(stock(l)[i]))
                assert len(slots)==7
                out += [f'theorem bud35x{i} : Wren.Stem addWrow{i} :=',
                        f'  Wren.stem (C:={arr(map(seat,slots))}) {name_arm(i)[1]} stampedWx{i} (by decide +kernel)','']
        else:
            out=start('TrioTip',*sorted({charge(l,i)[0] for i in ids}))+['open Saddle.Gauge.Trio','']
            for i in ids:
                U=stock(l)[i]
                u,g=data(U)
                if l=='5':
                    slots=dominoes(set(U)|front)
                    assert len(slots)==4
                    rule='four (C:='+arr(map(seat,slots))+')'
                    m,n=2,4
                else:
                    E,p,w,h=spot(U)
                    rule=f'seven (E:={E}) (p:={p}) (w:={w}) (g:={h})'
                    m,n=7,1
                out += [f'theorem {receipt(l,i)[1]} : Tip add{l}row{i} {m} {n} := by',
                        f'  apply {rule} {charge(l,i)[1]}',
                        f'  · exact from_print (u:={u}) (g:={g}) (by decide +kernel)',
                        '  decide +kernel','']
        emit(Nm,out)


def supplies():
    for l in ('5','V','W'):
        if l!='W':fresh(l)
        extras(l)


def board(j,t,l):
    return f'Wren{l}c{j}p{t}'


def labels(j,t,l):
    C,S,*_=spec(j)
    s=S[t]
    I,X=at(j,t,l)
    R=[p for p in C if p not in port(*s)]
    hit=[bump(R,turn(x,s)) for x in stock(l)]
    assert set(I)=={i for i,h in enumerate(hit) if not h} and len(set(I))==len(I)
    return arr(h or f'.save {I.index(i)}' for i,h in enumerate(hit))


def panels(j,t,l):
    H=base(j)
    s=seat(spec(j)[1][t])
    I,X=at(j,t,l)
    name=board(j,t,l)
    marks=labels(j,t,l)
    step=24 if l=='W' else len(I)
    units=[]
    for offset in range(0,len(I),step):
        ids=I[offset:offset+step]
        nm=name+'s'+str(offset) if l=='W' else name
        mods=sorted({receipt(l,i)[0] for i in ids})
        out=start(hub(j),*mods)+[f'namespace {nm}','open Saddle.Gauge.Trio',
              f'def site : Seat := {s}','def panes : List Panel := [',
              '  '+',\n  '.join(f'⟨turned site add{l}row{d},{i},{mask(X[i])},{mask(closed(X[i]))}⟩'
                                  for i,d in enumerate(ids,offset))+']','']
        if l=='W':
            out+=['theorem credit : Wren.Bundle site panes := by']
            out+=[f'  refine Wren.Bundle.add {receipt(l,d)[1]} ?_' for d in ids]
            out+=['  exact Wren.Bundle.nil _','',
                  f'theorem checked : Wren.Side {H} site panes :=',
                  '  Wren.Side.make credit (by decide +kernel)','']
            units.append(nm)
        else:
            arg='2 4' if l=='5' else '7 1'
            out+=[f'theorem credit : Pack site {arg} panes := by']
            out+=[f'  refine Pack.add {receipt(l,d)[1]} ?_' for d in ids]
            out+=[f'  exact Pack.nil site {arg}','',
                  f'theorem good : Short {H} site add{l} {arg} panes := by',
                  f'  refine make_short credit ?_ ?_ ?_ {marks} ?_',
                  '  all_goals decide +kernel','']
        emit(nm,out+['end '+nm])
    if l=='W':
        out=start(*units)+[f'namespace {name}',f'def site : Seat := {s}',
              'def panes := '+' ++ '.join(n+'.panes' for n in units),'',
              f'theorem whole : Wren.Side {H} site panes :=',
              '  '+combine([n+'.checked' for n in units],'Wren.Side.append'),'',
              f'theorem good : Wren.Rack {H} site panes := by',
              f'  refine Wren.attach whole ?_ ?_ {marks} ?_',
              '  all_goals decide +kernel','',f'end {name}']
        emit(name,out)


def drawers():
    for j in range(len(centres(8))):
        for t in sorted({u for u,_ in spec(j)[3]}):
            for l in ('5','V'):
                panels(j,t,l)
        for t in sorted({v for _,v in spec(j)[3]}):
            panels(j,t,'W')


from lean_pier_matrix import table


def short(a):
    return {10:'5',19:'V'}[a]


def link(a,j,k,u,v):
    H=base(j)
    label=short(a)
    L=board(j,u,label)
    R=board(j,v,'W')
    name=f'WrenLink{a}c{j}p{k}'
    _,X=at(j,u,label)
    _,Y=at(j,v,'W')
    pr=credit(j,u,v)
    n,lines=table(L+'.panes',R,X,Y)
    out=start('WrenList',L,R,pr)+[f'namespace {name}','']+lines
    out+=[f'theorem fixed : FixedOrder {H} {L}.site {R}.site := by',
          f'  apply FixedOrder.check {hub(j)}.turns','  decide +kernel','',
          f'def book : Part := ⟨({L}.site,{R}.site),layouts false {H} {L}.panes {R}.panes,',
          f'    tally {n} 0 Saddle.identity⟩','',
          f'theorem checked : Listed (OfTree {a}) 18 35 {H} add{label} addW book :=',
          f'  Wren.list (by decide) {pr}.price {L}.good {R}.good',
          f'    {hub(j)}.buds (by decide) (by decide) (by decide +kernel) matrix fixed','',
          f'end {name}']
    emit(name,out)
    return name,n


def page(a,j):
    H=base(j)
    label=short(a)
    name=f'WrenMenu{a}c{j}'
    pairs=spec(j)[3]
    counts=[link(a,j,k,u,v) for k,(u,v) in enumerate(pairs)]
    parts=[q for q,_ in counts]
    assert parts
    out=start(*parts)
    out+=[f'namespace {name}','',
          'def casesAt : List Part := '+arr(p+'.book' for p in parts),
          f'def entry := page {H} casesAt','',
          f'theorem all_at : ∀ w ∈ casesAt, Listed (OfTree {a}) 18 35 {H} add{label} addW w := by',
          '  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
          '  rcases h with '+'|'.join('rfl' for _ in parts)]
    out+=['  · exact '+p+'.checked' for p in parts]
    out+=['',f'theorem positive : VerifiedPage (OfTree {a}) 20 37 entry := by',
          f'  apply listed_page all_at {hub(j)}.turns',
          '  unfold Different','  decide +kernel','',
          f'theorem route : Books.Reed.Venue add{label} addW entry.stock 4 0 {H} :=',
          f'  {hub(j)}.desk (fun _ h => listed_cover all_at h)','',
          f'end {name}']
    emit(name,out)
    return name,sum(n for _,n in counts)


def result(a):
    live=[j for j in range(len(centres(8))) if spec(j)[3]]
    dry=[hub(j) for j in range(len(centres(8))) if j not in live]
    M=[page(a,j) for j in live]
    name=f'ShoreTree{a}'
    n=sum(k for _,k in M)
    assert n=={10:43512,19:107298}[a],(a,n,M)
    tag=f'⟨{n},0,0,0⟩'
    out=start('ShoreCount',f'WrenWay{a}',*dry,*(p for p,_ in M))
    out += [f'namespace {name}',
            'def leaves := '+arr(p+'.entry' for p,_ in M),
            'def family := leaves.flatMap Page.stock','',
            f'theorem all_pages : ∀ p ∈ leaves, VerifiedPage (OfTree {a}) 20 37 p := by',
            '  intro p h','  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in M)]
    out+=['  · exact '+p+'.positive' for p,_ in M]
    out+=['',f'theorem cover : ∀ A, OfTree {a} A → Within family A := by',
          f'  apply Books.Reed.covers{a}']
    for j in range(len(centres(8))):
        if j not in live:
            out += [f'  refine OnStock.cons ({hub(j)}.desk ?_) ?_',
                    f'  · simp [{hub(j)}.choices]']
        else:
            i=live.index(j)
            q=M[i][0]
            out+=[f'  refine OnStock.cons ({q}.route.mono ?_) ?_',
                  f'  · exact fun _ k => List.mem_flatMap.mpr ⟨{q}.entry,List.mem_of_getElem? (i:={i}) rfl,k⟩']
    out+=['  exact OnStock.nil _','',
          f'theorem verified : Result (OfTree {a}) family {tag} := by',
          f'  have s : total (leaves.map Page.score)={tag} := by decide +kernel',
          '  rw [← s]',
          '  exact assemble all_pages (by_marks (by decide +kernel)) cover','',
          f'theorem frequencies : Frequencies {a} {tag} := verified.count','',f'end {name}']
    emit(name,out)

def main():
    hubs()
    supplies()
    drawers()
    result(10)
    result(19)


if __name__=='__main__':
    check(main)
