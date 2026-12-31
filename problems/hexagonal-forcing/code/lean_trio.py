"""Kernel-checked three-arm joins at order ten.

Keep the short arm marked in rows 17 and 23. The old local
coordinate tables supply only centre and socket certificates.
Lean checks the test on every allowed ordered triple.
"""
from functools import cache
from itertools import permutations
from nine_frames import centres, seats, tables, transforms, match
from lean_capes import (usable_ids, turn, bump, arm_mark, stock as c_stock, start,
                        dominoes, points, save, check, port, closed, front, data, arm_ref)
from lean_nine_centers import tag_list, port_list, seat, pose, arr, shuffle, nodes, opt_order, row
from lean_nine_ends import short_rows
from lean_long_frames import mask
from lean_joint_frames import token


@cache
def triples(a,j):
    regular=a==15
    C=centres(5 if regular else 6)[j]
    k=1 if regular else 2
    L, states = seats(C,0)
    S=[s for s,_,_ in L]
    P, ids,_,_=tables(C)[2]
    G=list(transforms(C,set(C)))
    actions=[tuple(next(r for r,t in enumerate(S) if match(s,t,g)) for s in S) for g in G]
    def canon(t):
        return tuple(sorted(t)) if regular else (t[0],)+tuple(sorted(t[1:]))
    choices=set()
    need=short_rows(C,0)
    for x,y,z in permutations(range(len(S)),3):
        first = L[x][2]
        m=(1<<L[y][2])|(1<<L[z][2])
        for f, pins in states:
            frozen=m
            if regular or ((f >> first) & 1) != (first in P.sources):
                frozen|=1<<first
            if (pins & ~frozen).bit_count()<k:
                need.add((f,pins))
                break
        else:
            choices.add(min(canon([g[x],g[y],g[z]]) for g in actions))
    return C,L,G,sorted(choices),need,actions


@cache
def arms(a,j,u,label):
    C,L,_,_,_,_=triples(a,j)
    s = L[u][0]
    r = c_stock(label)
    I = list(usable_ids(C,s,r))
    return I,[turn(r[i],s) for i in I]


def label(a):
    return {15:'6',17:'5',23:'V'}[a]


def emit(name, lines):
    save('lean_trio',name,lines)


def stem(a,j):
    return f'TriHub{a}c{j}'


def base(a,j):
    return f'cells5x{j}' if a == 15 else (f'best3_{j}' if j<4 else 'other3_0')


def mesh(a,j):
    return f'NineBaseFS{j}' if a == 15 else f'NineBaseSF{j}'


def site3(S,tr):
    return '('+','.join(seat(S[i]) for i in tr)+')'


def header(*mods):
    return start(*mods)+['open Saddle.Gauge.Trio','']


def hub(a,j):
    assert a in [15,17]
    C,L,G,cs,need,actions=triples(a,j)
    k=1 if a==15 else 2
    free='true' if a==15 else 'false'
    H=base(a,j)
    Nm=stem(a,j)
    H0=mesh(a,j)
    S=[r[0] for r in L]
    sizes,fields,view=tables(C)
    m=sizes[2]
    P,order,_,_=view
    ports=[(i,t in P.sources) for s,i,t in L]
    tags=shuffle(need,order)
    assert set(S)==set(dominoes(C))
    out=header('TrioRoute','TrioFloor','BudMask',H0)
    out+=[f'namespace {Nm}',f'open {H0}','',tag_list(tags),port_list(m,ports),
          f'def pick (x : Fin {m}) : Seat := '+
          ''.join(f'if x.val={i} then {seat(s)} else ' for (i,d),s in zip(ports,S))+'((0,0),0)',
          'def sites : List Seats := '+arr(site3(S,t) for t in cs),
          'def group : List Pose := '+arr(map(pose,G)), '',
          'theorem bounds : Pruned order 0 tags posts := by',
          '  refine ⟨geometry.law,?_,?_⟩', '  · decide +kernel','  · unfold sweep','    decide +kernel','',
          f'theorem found : ∀ x ∈ posts, SeatsAt {H} mesh.block [x] [pick x.1] := by',
          '  unfold SeatsAt', '  decide +kernel', '']
    for r,(i,d) in enumerate(ports):
        pair=f'({i},{str(d).lower()})'
        out+=[f'private theorem loc{r} : ∀ y ∈ posts, ∀ z ∈ posts,',
              f'    Price3 {k} {free} tags {pair} y z →',
              f'      Saddle.Gauge.Trio.Allowed {free} {H} sites group {seat(S[r])} (pick y.1) (pick z.1) := by',
              '  decide +kernel','']
    out+=[f'theorem filter_ok : Pass {H} {k} {free} tags posts pick sites group := by',
          '  intro x e',
          '  simp only [posts,List.mem_cons,List.not_mem_nil,or_false] at e',
          '  rcases e with '+'|'.join(['rfl']*len(ports))]
    out+=[f'  · exact loc{r}' for r in range(len(ports))]
    out+=['','theorem complete {Z : Stock}'+('' if a==15 else ' {W : Stock}'),
          f'    (h : ∀ v ∈ sites, Gallery {"add6" if a==15 else "W"} Z {H} v) :',
          f'    Route3 {"add6" if a==15 else "W"} Z {k} {free} {H} :=',
          '  routed3 '+('(fun _ => rfl)' if a==15 else '(by simp)')+
          ' (geometry.identify (by decide) shell) bounds found filter_ok h','',
          f'theorem motions : AllTurns {H} group := by',
          '  apply all_turns (by decide +kernel)','  unfold Survey','  decide +kernel','',
          'def live : List Seat := '+arr(map(seat,S)),'',
          f'theorem starts : Buds {H} {H}.toFinset {len(S)} live := by decide +kernel','']
    for u in sorted({x for t in cs for x in t}):
        i=ports[u][0]
        s=S[u]
        out += [f'theorem port{u} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by',
                f'  apply mesh.socket_at (s:={seat(s)}) geometry.layout',
                '  · decide +kernel','  · decide +kernel','  · unfold QuotientData.Hits','    decide +kernel','']
    emit(Nm,out+['end '+Nm])



@cache
def previous():
    from lean_capes import tips
    return set(tips(4,0)+tips(4,1))


def extra_tip(i):
    return f'TriTip6x{i//6}'


def ends(I):
    todo={}
    for i in sorted(I-previous()):
        todo.setdefault(extra_tip(i),[]).append(i)
    for Nm,ids in todo.items():
        out=start('BudMask',*sorted({arm_ref('6',i)[0] for i in ids}))
        for i in ids:
            U=c_stock('6')[i]
            u,g=data(U)
            slots=dominoes(set(U)|front)
            assert len(slots)==5
            cap=arr(map(seat,slots))
            out += [f'theorem approved6x{i} : EndProof add6row{i} 3 5 := by',
                    f'  apply certified_end (C:={cap}) {arm_ref("6",i)[1]}',
                    f'  · exact from_print (u:={u}) (g:={g}) (by decide +kernel)',
                    '  decide +kernel','']
        emit(Nm,out)


def rack(a,j,t,l):
    return f'TriRack{a}c{j}d{t}b{l}'


def ladders(a,j):
    from lean_cape_trays import panel
    C,L,_,cs,_,_=triples(a,j)
    use=set(i for t in cs for i in t[0 if a==15 else 1:])
    for t in sorted(use):
        Nm=rack(a,j,t,'6')
        I,X=arms(a,j,t,'6')
        _,txt,Y=panel(base(a,j),C,L[t][0],Nm,'6',I)
        assert X==Y
        mods={arm_mark('6',i)[0] if i in previous() else extra_tip(i) for i in I}
        emit(Nm,header('BudMask',stem(a,j),*sorted(mods))+txt)


def first():
    U=set()
    for a in (15,17):
        for j in range(len(centres(5 if a==15 else 6))):
            hub(a,j)
            for t in triples(a,j)[3]:
                for i in t[0 if a==15 else 1:]:
                    U.update(arms(a,j,i,'6')[0])
    ends(U)
    for a in (15,17):
        for j in range(len(centres(5 if a==15 else 6))):
            ladders(a,j)



def spot(U):
    from lean_shores import windows, transform, PAIRS
    A=front|set(U)
    for p in sorted(A):
        todo=set(A)-{p}
        while todo:
            W=[min(todo)]
            todo.remove(W[0])
            for v in W:
                for q in sorted(closed({v})&todo):
                    W.append(q)
                    todo.remove(q)
            if len(W)!=7 or not set(W)<=set(U):
                continue
            for _,X,B in windows(set(W)|{p}):
                if p not in B:
                    continue
                j,g=transform(X,B)
                M,V=PAIRS[j]
                return points(W[::-1]),str(p).replace(' ',''),f'({points(M)},{points(V)})',pose(g)
    raise AssertionError(U)


def short_label(l,i):
    return f'TriTip{l}x{i//6}',f'short{l}x{i}'


def short_ends(l):
    I={i for j in range(len(centres(6))) for x,y,z in triples(17,j)[3] for i in arms(17,j,x,l)[0]}
    todo={}
    for i in sorted(I):
        todo.setdefault(short_label(l,i)[0],[]).append(i)
    for Nm,ids in todo.items():
        out=header('TrioTip',*sorted({arm_ref(l,i)[0] for i in ids}))
        for i in ids:
            U=c_stock(l)[i]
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
            out += [f'theorem {short_label(l,i)[1]} : Tip add{l}row{i} {m} {n} := by',
                    f'  apply {rule} {arm_ref(l,i)[1]}',
                    f'  · exact from_print (u:={u}) (g:={g}) (by decide +kernel)',
                    '  decide +kernel','']
        emit(Nm,out)



def short_rack(j,t,l):
    C,L,_,_,_,_=triples(17,j)
    H=base(17,j)
    name=rack(17,j,t,l)
    s=L[t][0]
    rows=c_stock(l)
    ref='add'+l
    m,n=(2,4) if l=='5' else (7,1)
    seq,X=arms(17,j,t,l)
    R=[p for p in C if p not in port(*s)]
    hit=[bump(R,turn(x,s)) for x in rows]
    assert set(seq)=={i for i,r in enumerate(hit) if not r} and len(seq)==len(set(seq))
    marks=[v or f'.save {seq.index(i)}' for i,v in enumerate(hit)]
    mods=set(short_label(l,d)[0] for d in seq)
    out=header('TrioTip',stem(17,j),*sorted(mods))
    out += [f'namespace {name}',f'def site : Seat := {seat(s)}',
            f'def trace : List Mark := {arr(marks)}','']
    if not seq:
        out += [f'theorem denied : Accepts {H} site {ref} [] :=',
                '  accepts_of trace (by decide +kernel)','']
    else:
        out += ['def panes : List Panel := [',
                '  '+',\n  '.join('⟨'+points(x)+f',{i},{mask(x)},{mask(closed(x))}⟩'
                           for i,x in enumerate(X))+']','']
        p=f'Pack.nil site {m} {n}'
        for i,d in reversed(list(enumerate(seq))):
            x=X[i]
            p=(f'Pack.add (s:=site) (D:={ref}row{d}) (i:={i}) '
               f'(u:={mask(x)}) (v:={mask(closed(x))})\n    {short_label(l,d)[1]} (\n    {p})')
        out += [f'theorem allow : Pack site {m} {n} panes :=','  '+p,'',
                f'theorem good : Short {H} site {ref} {m} {n} panes := by',
                '  refine make_short allow ?_ ?_ ?_ trace ?_',
                '  all_goals decide +kernel','']
    emit(name,out+[f'end {name}',''])


def second(a):
    l=label(a)
    short_ends(l)
    for j in range(len(centres(6))):
        for t in sorted({x for x,_,_ in triples(17,j)[3]}):
            short_rack(j,t,l)
    result(a)



def home(a):
    return 15 if a==15 else 17


def number(a):
    return 22 if a==15 else 18


def panels(a,j,t):
    for i,l in zip(t,[label(a),'6','6']):
        b=home(a)
        yield rack(b,j,i,l),arms(b,j,i,l)[1]


def contacts(a,j):
    uses={}
    for t in triples(home(a),j)[3]:
        ps=list(panels(a,j,t))
        if not all(X for _,X in ps):
            continue
        for h,k in ((0,1),(0,2),(1,2)):
            if h==1 and a==23:
                continue
            x,X=ps[h]
            y,Y=ps[k]
            uses[x,y]=X,Y
    if not uses:
        return
    out=header('TrioLaw',*sorted({x for p in uses for x in p}))
    for (x,y),(X,Y) in sorted(uses.items()):
        A='cross'+x+'To'+y
        wit='[\n  '+',\n  '.join(arr(token(p,q) for q in Y) for p in X)+']'
        out += [f'private def {A} : List (List (ℕ × ℕ)) := {wit}','',
                f'theorem {A}_exact : Desk12.ExactPair {x}.panes {y}.panes :=',
                f'  Desk12.certified_exact (K:={A}) (by decide +kernel)','']
    emit(f'TriScreen{a}c{j}',out)


def credit(a,j,t):
    C,L,_,_,_,_=triples(home(a),j)
    sizes,_,view=tables(C)
    m=sizes[2]
    full=(1<<m)-1
    x,y,z=t
    i,b,c=[L[r][1] for r in t]
    B=full^(1<<i | 1<<b | 1<<c)
    H=base(home(a),j)
    s,u,v=[seat(L[r][0]) for r in t]
    def line(name,f,k):
        bins,rs=nodes(*view,start=(f,B),choose_order=opt_order)
        assert not any(bins[:k]),(a,j,t,bins)
        return [f'def {name} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
    out=line('bound',full,1)
    if a!=15:
        out+=line('second',full^(1<<i),2)
    kind='ThreeSite' if a==15 else 'ForkPriceCore'
    cost=' 1' if a==15 else ''
    rule='centred' if a==15 else 'priced'
    more='' if a==15 else ' second ?_'
    out += [f'theorem floor : {kind} {H}.toFinset (Saddle.cap {s}) (Saddle.cap {u}) (Saddle.cap {v})',
            f'    (tint ({s} : Seat).2) (tint ({u} : Seat).2) (tint ({v} : Seat).2){cost} := by',
            f'  refine geometry.{rule} (s:={s}) (t:={u}) (u:={v})',
            f'    port{x} port{y} port{z} ?_ ?_ ?_ ?_ ?_ ?_ bound ?_{more} ?_ ?_ ?_',
            *['  · unfold simple; decide +kernel']*3,
            '  all_goals decide +kernel','']
    return out


def item_name(a,j,t):
    return f'TriCase{a}c{j}x' + ''.join(map(str,t))


def case(a,j,t):
    Nm=item_name(a,j,t)
    b=home(a)
    H=base(b,j)
    S=[r[0] for r in triples(b,j)[1]]
    v=site3(S,t)
    ps=list(panels(a,j,t))
    mods=[stem(b,j),*(n for n,X in ps)]
    good=f'theorem valid : Good {a} {number(a)} {H} add{label(a)} entry := by'
    if not all(X for _,X in ps):
        n=next(i for i,(_,X) in enumerate(ps) if not X)
        out=header('TrioLaw',*mods)+[f'namespace {Nm}',f'def entry : Item := ⟨{v},[],0⟩','',
             good,f'  exact Saddle.Gauge.Trio.empty (dead{"LMR"[n]} {ps[n][0]}.denied)','',f'end {Nm}']
        emit(Nm,out)
        return 0
    (p,X),(q,Y),(r,Z)=ps
    def edge(l,m):
        return f'cross{l}To{m}_exact'
    ok=[{z for z,u in enumerate(Z) if not bump(x,u)} for x in X]
    on=[{z for z,u in enumerate(Z) if not bump(y,u)} for y in Y]
    n=sum(len(ok[i]&on[k]) for i,x in enumerate(X) for k,y in enumerate(Y) if not bump(x,y))
    mods+=['TrioLaw' if a==15 else 'TrioShort',f'TriScreen{a}c{j}']
    if a==23:
        mods.append(f'TriScreen17c{j}')
    out=header(*mods)+[f'namespace {Nm}',f'open {stem(b,j)} {mesh(b,j)}','']
    if a!=23:
        out+=credit(a,j,t)
        f='floor'
    else:
        f=f'{item_name(17,j,t)}.floor'
        out=[f'import {item_name(17,j,t)}']+out
    out += [f'def entry : Item := ⟨{v},plots {H} {p}.panes {q}.panes {r}.panes,{n}⟩','',good,
            f'  have h : Saddle.Gauge.Trio.Legal {a} {number(a)} {H} {v} {p}.panes {q}.panes {r}.panes := by']
    R=arr(seat(s) for i,s in enumerate(S) if i not in t)
    rule={15:'row15',17:'rowS',23:'rowS'}[a]
    tag={15:'',17:' (.inl ⟨rfl,rfl,rfl⟩)',23:' (.inr ⟨rfl,rfl,rfl⟩)'}[a]
    out += [f'    refine {rule} (R:={R}){tag} {f} {p}.good {q}.good {r}.good starts ?_ ?_ ?_ ?_ ?_ ?_',
            '    all_goals decide +kernel',
            '  exact h.record motions (by decide +kernel)',
            f'    ⟨{edge(p,q)}, {edge(p,r)}, {edge(q,r)}⟩',
            f'    {p}.good.screen {q}.good.screen {r}.good.screen (by decide +kernel)','',f'end {Nm}']
    emit(Nm,out)
    return n


def menu(a,j):
    b=home(a)
    idx=stem(b,j)
    H=base(b,j)
    need=triples(b,j)[3]
    contacts(a,j)
    names=[item_name(a,j,t) for t in need]
    counts=[case(a,j,t) for t in need]
    Nm=f'TriMenu{a}c{j}'
    rate='1 true' if a==15 else '2 false'
    out=header('TrioLaw',idx,*names,*([] if names else ['Tails'+label(a)]))+[f'namespace {Nm}',f'open {idx}','',
         'def items : List Item := '+arr(n+'.entry' for n in names),'',
         f'theorem checked : ∀ I ∈ items, Good {a} {number(a)} {H} add{label(a)} I := by']
    if names:
        out+=['  intro I h','  simp only [items,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join(['rfl']*len(names)),
              *[f'  · exact {n}.valid' for n in names]]
    else:
        out+=['  simp [items]']
    out+=['',f'def bundle : Folder := folder {H} items','',
          f'theorem verified : Complete {a} {number(a)} bundle :=',
          '  organize checked motions (by decide +kernel)','',
          f'theorem route : Route3 add{label(a)} bundle.data {rate} {H} := by',
          f'  apply {idx}.complete',
          '  intro v h','  exact Good.gallery checked h','',f'end {Nm}']
    emit(Nm,out)
    return Nm,sum(counts)


def result(a):
    b=home(a)
    M=[menu(a,j) for j in range(len(centres(5 if a==15 else 6)))]
    words={15:'Fifteen',17:'Seventeen',23:'TwentyThree'}
    rate='1 true' if a==15 else '2 false'
    H='grid5' if a==15 else 'Grow.matchList'
    n=sum(x for _,x in M)
    assert n=={15:7562,17:6802,23:17431}[a]
    Nm=f'TriResult{a}'
    out=header('Trio'+words[a],*(q for q,_ in M))+[f'namespace {Nm}','',
         'def books : List Folder := '+arr(q+'.bundle' for q,_ in M),'',
         f'theorem checked : ∀ I ∈ books, Complete {a} {number(a)} I := by',
         '  intro I h','  simp only [books,List.mem_cons,List.not_mem_nil,or_false] at h',
         '  rcases h with '+'|'.join(['rfl']*len(M)),
         *[f'  · exact {q}.verified' for q,_ in M],'',
         'def full : Stock := books.flatMap Folder.data','',
         f'theorem included : OnStock (Route3 add{label(a)} full {rate}) {H} := by']
    for q,_ in M:
        out+=[f'  refine OnStock.cons ({q}.route.mono ?_) ?_',
              f'  · exact fun _ k => List.mem_flatMap.mpr ⟨{q}.bundle,by simp [books],k⟩']
    out += ['  exact OnStock.nil _','',
            f'theorem classes : Roster (OfTree {a}) full ∧ CountsClasses (OfTree {a}) {n} :=',
            '  finish checked (simple_tiles (by decide +kernel)) (by decide +kernel)',
            f'    (Books.Trio.covers{a} included)','',f'end {Nm}']
    emit(Nm,out)


def main():
    first()
    result(15)
    second(17)
    second(23)


if __name__=='__main__':
    check(main)
