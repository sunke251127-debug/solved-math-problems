"""Collision matrices, completeness and isometry classes for trees 8, 9, 18.
A blockwise decomposition of the right side is used for long rows.
"""
from lean_lark_panels import (kind,heads,sites,coords,module,task,start,save,check,
                              spec,mesh,base,stem,rack,arms,triples,arr,combine)
from lean_pier_matrix import table


def emit(n,out):
    save('lean_lark_pages',n,out)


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
    return {8:('FS','6',22,2,1),9:('SF','5',18,3,0),18:('SF','V',18,3,0)}[a]


def link(a,j,k,u,v):
    tag,label,nl,_,_=layout(a)
    b=kind(tag)
    name=f'LarkLink{a}c{j}k{k}'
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
    deps=[L,R,ref,hub,'LarkList','LarkMatrix']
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
    fn='row8' if a==8 else 'rowS (by decide)'
    out += [f'theorem fixed : FixedOrder {H} {L}.site {R}.site := by',
            f'  apply FixedOrder.check {hub}.motions','  decide +kernel','',
            f'def book : Part := ⟨({L}.site,{R}.site),layouts false {H} {L}.panes {R}.panes,',
            f'    tally {n} 0 Saddle.identity⟩','',
            f'theorem checked : Listed (OfTree {a}) {nl} 44 {H} add{label} addG8 book :=',
            f'  Heron.{fn} {mo}.center{u}x{v} {L}.good {R}.verified',
            f'    {hub}.starts (by decide +kernel) (by decide +kernel) (by decide +kernel) matrix fixed',
            '',f'end {name}']
    emit(name,start(*deps)+out)
    return name,n


def page(a,j):
    tag,label,nl,p,q=layout(a)
    b=kind(tag)
    name=f'LarkMenu{a}c{j}'
    mo=mesh(b,j)
    H=base(b,j)
    hub=stem(b,j)
    parts=[link(a,j,k,u,v) for k,(u,v) in enumerate(spec(tag,j)[2])]
    out=start('LarkList','LarkWay'+str(a),hub,'TailsG8',*(h for h,_ in parts))
    out+=[f'namespace {name}',f'open {mo}','',
          'def casesAt : List Part := '+arr(h+'.book' for h,_ in parts),
          f'def entry := page {H} casesAt','',
          f'theorem all_at : ∀ w ∈ casesAt, Listed (OfTree {a}) {nl} 44 {H} add{label} addG8 w := by']
    if parts:
        out += ['  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
                '  rcases h with '+'|'.join('rfl' for _ in parts)]
        out+=['  · exact '+h+'.checked' for h,_ in parts]
    else:
        out+=['  simp [casesAt]']
    out+=['',f'theorem positive : VerifiedPage (OfTree {a}) {2+nl} 46 entry := by',
          f'  apply listed_page all_at {hub}.motions',
          '  unfold Different','  decide +kernel','',
          f'theorem route : Books.Reed.Venue add{label} addG8 entry.stock {p} {q} {H} :=',
          '  Books.Reed.venue_works (by simp) (geometry.identify (by decide) shell)',
          f'    {mo}.pruning {mo}.placed {mo}.checked (fun _ h => listed_cover all_at h)','',
          f'end {name}']
    emit(name,out)
    return name,sum(n for _,n in parts)


def result(a):
    tag,label,nl,_,_=layout(a)
    M=[page(a,j) for j in heads(tag)]
    name=f'ShoreTree{a}'
    n=sum(k for _,k in M)
    assert n=={8:37115,9:51199,18:124360}[a],(a,n,M)
    total=f'⟨{n},0,0,0⟩'
    out=start('ShoreCount','ReviewG8','SpursG8',*(p for p,_ in M))
    out += [f'namespace {name}',
            'def leaves := '+arr(p+'.entry' for p,_ in M),
            'def family := leaves.flatMap Page.stock','',
            f'theorem all_pages : ∀ p ∈ leaves, VerifiedPage (OfTree {a}) {2+nl} 46 p := by',
            '  intro p h','  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in M)]
    out+=['  · exact '+p+'.positive' for p,_ in M]
    out+=['',f'theorem cover : ∀ A, OfTree {a} A → Within family A := by',
          f'  apply Books.Reed.covers{a} (Books.Reed.right_eight addG8_checked spurG8)']
    for j,(q,_) in enumerate(M):
        out+=[f'  refine OnStock.cons ({q}.route.mono ?_) ?_',
              f'  · exact fun _ k => List.mem_flatMap.mpr ⟨{q}.entry,List.mem_of_getElem? (i:={j}) rfl,k⟩']
    out+=['  exact OnStock.nil _','',
          f'theorem verified : Result (OfTree {a}) family {total} := by',
          f'  have s : total (leaves.map Page.score)={total} := by decide +kernel',
          '  rw [← s]',
          '  exact assemble all_pages (by_marks (by decide +kernel)) cover','',
          f'theorem frequencies : Frequencies {a} {total} := verified.count','',f'end {name}']
    emit(name,out)


def main():
    for a in (8,9,18):
        result(a)


if __name__=='__main__':
    check(main)
