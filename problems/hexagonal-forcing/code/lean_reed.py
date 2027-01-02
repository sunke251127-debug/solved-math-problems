"""The two long sides of lengths 33 and 37 at order ten.

The left and right panels have the same credit 4 only before their
state-dependent terms are included. Reuse the five-port centre tests,
the eight-port leaf and the two-tile branch through a standard hub.
"""
from nine_frames import spec, stock, usable_ids, port, bump, turn
from lean_capes import start, save, check, seat, points, arr, closed, arm_ref
from lean_shores import used6
from lean_shore_long import used30
from lean_long_frames import mask
from lean_pier_matrix import table
from lean_cape_pages import combine


def emit(n,out):
    save('lean_reed',n,out)


def mesh(j):
    return f'NineBaseFS{j}'


def centre(j):
    return f'cells5x{j}'


def survey(j):
    return f'TriHub15c{j}'


def panels(j,t,label):
    C,S,_=spec('FS',j)
    s=S[t]
    base=centre(j)
    name=f'Reed7c{j}a{label}x{t}'
    U=stock(label)
    seq=usable_ids(C,s,U)
    R=[p for p in C if p not in port(*s)]
    X=[turn(U[d],s) for d in seq]
    hit=[bump(R,turn(x,s)) for x in U]
    assert set(seq)=={i for i,r in enumerate(hit) if not r} and len(seq)==len(set(seq))
    marks=[v or f'.save {seq.index(i)}' for i,v in enumerate(hit)]
    ref='add'+label
    if label=='W':
        parts,board,credit,order,amount=used30(),'DeepBoard','DeepPins',30,35
    else:
        parts,board,credit,order,amount=used6(),'Board','BoardLimbs',6,31
    step=16 if label=='P8' else 28
    pieces=[]
    for off in range(0,len(X),step):
        ids=seq[off:off+step]
        pkg=name+'s'+str(off)
        pieces.append((pkg,off,off+len(ids)))
        imports={arm_ref(label,d)[0] for d in ids}
        imports.update(f'ShoreInk{label}x{parts.index(d)//10}' for d in ids)
        out=start('ShoreLists','BudMask',mesh(j),*sorted(imports))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[off:off+step],off))+']','']
        for prop,tag,arg,index,fn in [
            (credit,'priced',' 4','j',lambda d:arm_ref(label,d)[1]),
            ('Lines','stamped','','i',lambda d:f'stamped{label}x{d}')]:
            p=f'{prop}.nil site{arg}'
            for i,d in reversed(list(enumerate(ids,off))):
                x=X[i]
                p=(f'{prop}.add (s:=site) (X:={ref}row{d}) ({index}:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    {fn(d)} (\n    {p})')
            out += [f'theorem {tag} : {prop} site{arg} panes :=','  '+p,'']
        out += [f'theorem board : {board} {base} site 4 {amount} panes := by',
                f'  have x : ∀ p ∈ panes, Saddle.Gauge.ClearAt {base} site {amount} p := by decide +kernel',
                '  exact ⟨fun _ i => (x _ i).sound,priced⟩','',f'end {pkg}']
        emit(pkg,out)
    names=[p for p,_,_ in pieces]
    out=start(*names)
    out+=[f'namespace {name}',f'def site : Seat := {seat(s)}',
          'def panes := '+' ++ '.join(p+'.panes' for p in names),'',
          f'def trace : List Mark := {arr(marks)}','',
          f'theorem screen : Accepts {base} site {ref} panes :=',
          '  accepts_of trace (by decide +kernel)','',
          f'theorem board : {board} {base} site 4 {amount} panes :=',
          '  '+combine([p+'.board' for p in names],board+'.append'),'',
          'theorem stamped : Lines site panes :=',
          '  '+combine([p+'.stamped' for p in names],'Lines.append'),'',
          f'theorem verified : Gauge.Tray{order} {base} site panes := by',
          '  refine ⟨?_,board,stamped,⟨?_,?_,fun _ i => (board.basic _ i).2.1⟩,screen⟩',
          '  · decide +kernel','  · decide +kernel','  decide +kernel','',f'end {name}']
    emit(name,out)
    return name,X,pieces


def ordered(j,k,u,v,left,right):
    name=f'ReedLink7c{j}p{k}'
    L,X,parts=left
    R,Y,_=right
    mo=mesh(j)
    p=mo+f'p{u}x{v}'
    H=centre(j)
    deps=[L,R,p,survey(j),'ReedPair']
    out=[f'namespace {name}','']
    if len(X)*len(Y)>3100:
        codes=[]
        n=0
        for part,i,e in parts:
            code=name+f'r{i}'
            count,lines=table(part+'.panes',R,X[i:e],Y)
            emit(code,start('RowStats',part,R)+['namespace '+code]+lines+['end '+code])
            codes.append(code)
            n+=count
        deps+=codes
        out += [f'theorem matrix : Charted false {L}.panes {R}.panes {n} 0 :=',
                '  '+combine([c+'.matrix' for c in codes],'Charted.add'),'']
    else:
        n,lines=table(L+'.panes',R,X,Y)
        out+=lines
    out += [f'theorem fixed : FixedOrder {H} {L}.site {R}.site := by',
            f'  apply FixedOrder.check {survey(j)}.motions','  decide +kernel','',
            f'def book : Part := ⟨({L}.site,{R}.site),layouts false {H} {L}.panes {R}.panes,',
            f'    tally {n} 0 Saddle.identity⟩','',
            f'theorem checked : Listed (OfTree 7) 31 35 {H} addP8 addW book :=',
            f'  Reed.listed7 {mo}.center{u}x{v} {L}.verified {R}.verified',
            '    (by decide +kernel) matrix fixed','',f'end {name}']
    emit(name,start(*deps)+out)
    return name,n


def page(j):
    H=centre(j)
    mo=mesh(j)
    name=f'ReedMenu7c{j}'
    _,_,pairs=spec('FS',j)
    L={i:panels(j,i,'P8') for i in sorted(set(u for u,v in pairs))}
    R={i:panels(j,i,'W') for i in sorted(set(v for u,v in pairs))}
    counts=[ordered(j,k,u,v,L[u],R[v]) for k,(u,v) in enumerate(pairs)]
    parts=[q for q,_ in counts]
    out=start('ReedSeven',*parts)
    out+=[f'namespace {name}',f'open {mo}','',
          'def casesAt : List Part := '+arr(p+'.book' for p in parts),
          f'def entry := page {H} casesAt','',
          f'theorem all_at : ∀ w ∈ casesAt, Listed (OfTree 7) 31 35 {H} addP8 addW w := by',
          '  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
          '  rcases h with '+'|'.join('rfl' for _ in parts)]
    out+=['  · exact '+p+'.checked' for p in parts]
    out+=['',f'theorem positive : VerifiedPage (OfTree 7) 33 37 entry := by',
          f'  apply listed_page all_at {survey(j)}.motions',
          '  unfold Different','  decide +kernel','',
          f'theorem route : Books.Reed.Venue addP8 addW entry.stock 2 1 {H} :=',
          '  Books.Reed.venue_works (by simp) (geometry.identify (by decide) shell)',
          f'    {mo}.pruning {mo}.placed {mo}.checked (fun _ h => listed_cover all_at h)','',
          f'end {name}']
    emit(name,out)
    return name,sum(n for _,n in counts)


def last(M):
    name='ShoreTree7'
    n=sum(k for _,k in M)
    assert n==36187
    tag=f'⟨{n},0,0,0⟩'
    out=start('ShoreCount',*(p for p,_ in M))
    out += [f'namespace {name}',
            'def leaves := '+arr(p+'.entry' for p,_ in M),
            'def family := leaves.flatMap Page.stock','',
            'theorem all_pages : ∀ p ∈ leaves, VerifiedPage (OfTree 7) 33 37 p := by',
            '  intro p h','  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in M)]
    out+=['  · exact '+p+'.positive' for p,_ in M]
    out+=['','theorem cover : ∀ A, OfTree 7 A → Within family A := by',
          '  apply Books.Reed.covers7']
    for j,(q,_) in enumerate(M):
        out+=[f'  refine OnStock.cons ({q}.route.mono ?_) ?_',
              f'  · exact fun _ k => List.mem_flatMap.mpr ⟨{q}.entry,List.mem_of_getElem? (i:={j}) rfl,k⟩']
    out+=['  exact OnStock.nil _','',
          f'theorem verified : Result (OfTree 7) family {tag} := by',
          f'  have s : total (leaves.map Page.score)={tag} := by decide +kernel',
          '  rw [← s]',
          '  exact assemble all_pages (by_marks (by decide +kernel)) cover','',
          f'theorem frequencies : Frequencies 7 {tag} := verified.count','',f'end {name}']
    emit(name,out)


def main():
    last([page(j) for j in range(3)])


if __name__=='__main__':
    check(main)
