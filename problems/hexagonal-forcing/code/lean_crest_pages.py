"""Collision matrices, completeness and isometry classes for trees 14, 16, 22.
A blockwise decomposition of the right side is used for long rows.
"""
from lean_crest_panels import (kind,heads,sites,coords,module,task,start,save,check,
                              spec,mesh,base,stem,rack,arms,triples,arr,combine)
from lean_pier_matrix import table


def emit(n,out):
    save('lean_crest_pages',n,out)


def cuts(L,X,tag,j,v):
    name=module(tag,j,v)
    groups=coords(tag,j,v)
    if len(X)*sum(len(Y) for _,Y,_ in groups)<=3250:
        n,q=table(L+'.panes',name,X,[y for _,Y,_ in groups for y in Y])
        return n,q,[]
    total=0
    refs=[]
    mods=[]
    l=0
    while l<len(groups):
        span=0
        h=l
        while h<len(groups):
            width=len(X)*len(groups[h][1])
            if span+width>3200 and h!=l:
                break
            h+=1
            span+=width
        items=[]
        dep=[L]
        for r in range(l,h):
            side=task(tag,j,v,r)
            dep.append(side)
            n,q=table(L+'.panes',side,X,groups[r][1])
            total+=n
            items+=['namespace row'+str(r)]+q+[f'end row{r}','']
        mods.append((l,h,dep,items))
        l=h
    return total,[],mods


def layout(a):
    return {14:('FS','6',22,2,1),16:('SF','5',18,3,0),22:('SF','V',18,3,0)}[a]


def predicate(a):
    return 'Swift.Detailed' if a==14 else 'Listed'


def certificate(a):
    return ('Swift.ReadPage (OfTree 14) 22 44' if a==14 else f'VerifiedPage (OfTree {a}) 20 46')


def link(a,j,k,u,v):
    tag,label,nl,_,_=layout(a)
    b=kind(tag)
    name=f'CrestLink{a}c{j}k{k}'
    su=spec(tag,j)[1][u]
    assert triples(b,j)[1][u][0]==su
    X=arms(b,j,u,label)[1]
    assert X
    L=rack(b,j,u,label)
    R=module(tag,j,v)
    H=base(b,j)
    mo=mesh(b,j)
    ref=mo+f'p{u}x{v}'
    hub=stem(b,j)
    n,txt,blocks=cuts(L,X,tag,j,v)
    deps=[L,R,ref,hub,'CrestList','LarkMatrix']
    out=[f'namespace {name}','']
    if not blocks:
        out+=txt
    else:
        refs=[]
        for l,h,ms,items in blocks:
            unit=f'{name}z{l}'
            deps.append(unit)
            emit(unit,start('LarkMatrix',*ms)+[f'namespace {name}']+items+[f'end {name}'])
            refs.extend(f'row{r}.matrix' for r in range(l,h))
        out += [f'theorem matrix : Charted false {L}.panes {R}.panes {n} 0 :=',
                '  '+combine(refs,'Charted.extend'),'']
    fn='row14' if a==14 else 'rowS (by decide)'
    out += [f'theorem fixed : FixedOrder {H} {L}.site {R}.site := by',
            f'  apply FixedOrder.check {hub}.motions','  decide +kernel','',
            f'def book : Part := ⟨({L}.site,{R}.site),layouts false {H} {L}.panes {R}.panes,',
            f'    tally {n} 0 Saddle.identity⟩','',
            f'theorem checked : {predicate(a)} (OfTree {a}) {nl} 44 {H} add{label} OuterPath6.stock book :=',
            f'  Swift.{fn} {mo}.center{u}x{v} {L}.good {R}.verified',
            f'    {hub}.starts (by decide +kernel) (by decide +kernel) (by decide +kernel) matrix fixed',
            '',f'end {name}']
    emit(name,start(*deps)+out)
    return name,n


def page(a,j):
    tag,label,nl,p,q=layout(a)
    b=kind(tag)
    name=f'CrestMenu{a}c{j}'
    mo=mesh(b,j)
    H=base(b,j)
    hub=stem(b,j)
    parts=[link(a,j,k,u,v) for k,(u,v) in enumerate(spec(tag,j)[2])]
    page_rule='Swift.read_page' if a==14 else 'listed_page'
    cover_rule='Swift.by_list' if a==14 else 'listed_cover'
    out=start('CrestList','CrestWay'+str(a),hub,'OuterPath6',*(h for h,_ in parts))
    out+=[f'namespace {name}',f'open {mo}','',
          'def casesAt : List Part := '+arr(h+'.book' for h,_ in parts),
          f'def entry := page {H} casesAt','',
          f'theorem all_at : ∀ w ∈ casesAt, {predicate(a)} (OfTree {a}) {nl} 44 {H} add{label} OuterPath6.stock w := by']
    if parts:
        out += ['  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
                '  rcases h with '+'|'.join('rfl' for _ in parts)]
        out+=['  · exact '+h+'.checked' for h,_ in parts]
    else:
        out+=['  simp [casesAt]']
    out+=['',f'theorem positive : {certificate(a)} entry := by',
          f'  apply {page_rule} all_at {hub}.motions',
          '  unfold Different','  decide +kernel','',
          f'theorem route : Books.Reed.Venue add{label} OuterPath6.stock entry.stock {p} {q} {H} :=',
          '  Books.Reed.venue_works (by simp) (geometry.identify (by decide) shell)',
          f'    {mo}.pruning {mo}.placed {mo}.checked (fun _ h => {cover_rule} all_at h)','',
          f'end {name}']
    emit(name,out)
    return name,sum(n for _,n in parts)


def result(a):
    tag,label,nl,_,_=layout(a)
    M=[page(a,j) for j in heads(tag)]
    name=f'ShoreTree{a}'
    n=sum(k for _,k in M)
    assert n=={14:58635,16:74285,22:180716}[a],(a,n,M)
    rule='Swift.collect' if a==14 else 'assemble'
    total=f'⟨{n},0,0,0⟩'
    out=start('ShoreCount',*(f'AllInner{s}' for s in 'ABCDE'),*(p for p,_ in M))
    out += [f'namespace {name}',
            'def leaves := '+arr(p+'.entry' for p,_ in M),
            'def family := leaves.flatMap Page.stock','',
            f'theorem all_pages : ∀ p ∈ leaves, {certificate(a)} p := by',
            '  intro p h','  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in M)]
    out+=['  · exact '+p+'.positive' for p,_ in M]
    out+=['',f'theorem cover : ∀ A, OfTree {a} A → Within family A := by',
          f'  apply Books.Reed.covers{a} (Books.Reed.right_six OuterPath6.checked innerA_cover innerB_cover innerC_cover innerD_cover innerE_cover)']
    for j,(q,_) in enumerate(M):
        out+=[f'  refine OnStock.cons ({q}.route.mono ?_) ?_',
              f'  · exact fun _ k => List.mem_flatMap.mpr ⟨{q}.entry,List.mem_of_getElem? (i:={j}) rfl,k⟩']
    out+=['  exact OnStock.nil _','',
          f'theorem verified : Result (OfTree {a}) family {total} := by',
          f'  have s : total (leaves.map Page.score)={total} := by decide +kernel',
          '  rw [← s]',
          f'  exact {rule} all_pages (by_marks (by decide +kernel)) cover','',
          f'theorem frequencies : Frequencies {a} {total} := verified.count','',f'end {name}']
    emit(name,out)


def main():
    for a in (14,16,22):
        result(a)


if __name__=='__main__':
    check(main)
