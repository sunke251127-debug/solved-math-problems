"""Count each 29/37 family by exact masks on the six-port centres.

When both lists have verified coordinate bounds injectivity of the mask
field proves coverage for the entire rectangle. Otherwise keep the older
pairwise certificates. Each count is recomputed in the kernel.
"""
from lean_cliff_panels import (TYPES, spec, left, position, other, segment,
                               place_w, right, left_mask, right_mask, mask,
                               closed, start, save, check, arr, combine, mesh, base)
from lean_trio import stem
from lean_pier_matrix import table


def emit(name,out):
    save('lean_cliff_pages',name,out)


def matrix(t,j,u,v):
    rows=position(t,j,u)
    R=other(j,v)
    Y=place_w(j,v)[1]
    halo=[int(mask(closed(y)),16) for y in Y]
    left_id=left(t,j,u)
    out=[]
    refs=[]
    total=0
    for h,(p,_,X,_) in enumerate(rows):
        L=segment(t,j,u,p)
        if left_mask(X) and right_mask(Y):
            n=sum(not (x&y) for x in [int(mask(w),16) for w in X] for y in halo)
            out += [f'theorem part{p} : Charted false {L}.panes {R}.panes {n} 0 :=',
                    f'  ⟨tight_all {L}.ink {R}.ink,by decide +kernel,by decide +kernel⟩','']
            refs.append(f'part{p}')
        else:
            n,lines=table(L+'.panes',R,X,Y)
            out+=[f'namespace row{p}']+lines+[f'end row{p}','']
            refs.append(f'row{p}.matrix')
        total+=n
    out += [f'theorem matrix : Charted false {left_id}.panes {R}.panes {total} 0 :=',
            '  '+combine(refs,'Charted.add'),'']
    return total,out


def link(t,j,k,u,v):
    L=left(t,j,u)
    R=other(j,v)
    Z=right(t)
    H=base(17,j)
    mo=mesh(17,j)
    hub=stem(17,j)
    n,txt=matrix(t,j,u,v)
    name=f'CliffLink{t}c{j}k{k}'
    out=start('CliffList',L,R,mo+f'p{u}x{v}',hub)+[f'namespace {name}','']+txt
    out += [f'theorem fixed : FixedOrder {H} {L}.site {R}.site := by',
            f'  apply FixedOrder.check {hub}.motions','  decide +kernel','',
            f'def book : Part := ⟨({L}.site,{R}.site),layouts false {H} {L}.panes {R}.panes,',
            f'    tally {n} 0 Saddle.identity⟩','',
            f'theorem checked : Listed (OfTree {t}) 27 35 {H} {Z}.stock addW book :=',
            f'  Cliff.list (by decide) {mo}.center{u}x{v} {L}.verified {R}.good',
            f'    {hub}.starts (by decide +kernel) (by decide +kernel) (by decide +kernel) matrix fixed',
            '',f'end {name}']
    emit(name,out)
    return name,n


def page(t,j):
    name=f'CliffPage{t}c{j}'
    H=base(17,j)
    mo=mesh(17,j)
    hub=stem(17,j)
    Z=right(t)
    parts=[link(t,j,k,u,v) for k,(u,v) in enumerate(spec('SF',j)[2])]
    out=start('CliffList','ReedVenue',hub,Z,*(m for m,_ in parts))
    out+=[f'namespace {name}',f'open {mo}','',
          'def casesAt : List Part := '+arr(h+'.book' for h,_ in parts),
          f'def entry := page {H} casesAt','',
          f'theorem all_at : ∀ w ∈ casesAt, Listed (OfTree {t}) 27 35 {H} {Z}.stock addW w := by']
    if parts:
        out += ['  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
                '  rcases h with '+'|'.join('rfl' for _ in parts)]
        out+=['  · exact '+h+'.checked' for h,_ in parts]
    else:
        out+=['  simp [casesAt]']
    out+=['',f'theorem positive : VerifiedPage (OfTree {t}) 29 37 entry := by',
          f'  apply listed_page all_at {hub}.motions',
          '  unfold Different','  decide +kernel','',
          f'theorem route : Books.Reed.Venue {Z}.stock addW entry.stock 3 0 {H} :=',
          '  Books.Reed.venue_works (by simp) (geometry.identify (by decide) shell)',
          f'    {mo}.pruning {mo}.placed {mo}.checked (fun _ h => listed_cover all_at h)','',
          f'end {name}']
    emit(name,out)
    return name,sum(n for _,n in parts)


def result(t):
    M=[page(t,j) for j in range(5)]
    name=f'ShoreTree{t}'
    n=sum(k for _,k in M)
    print(t,[v for _,v in M],n)
    assert n=={11:179939,25:240433,26:219936,31:218463}[t],(t,n,M)
    total=f'⟨{n},0,0,0⟩'
    out=start('ShoreCount','CliffWay'+str(t),*(p for p,_ in M))
    out += [f'namespace {name}',
            'def leaves := '+arr(p+'.entry' for p,_ in M),
            'def family := leaves.flatMap Page.stock','',
            f'theorem all_pages : ∀ p ∈ leaves, VerifiedPage (OfTree {t}) 29 37 p := by',
            '  intro p h','  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in M)]
    out+=['  · exact '+p+'.positive' for p,_ in M]
    out+=['',f'theorem cover : ∀ A, OfTree {t} A → Within family A := by',
          f'  apply Books.Reed.covers{t}']
    for j,(q,_) in enumerate(M):
        out+=[f'  refine OnStock.cons ({q}.route.mono ?_) ?_',
              f'  · exact fun _ k => List.mem_flatMap.mpr ⟨{q}.entry,List.mem_of_getElem? (i:={j}) rfl,k⟩']
    out+=['  exact OnStock.nil _','',
          f'theorem verified : Result (OfTree {t}) family {total} := by',
          f'  have s : total (leaves.map Page.score)={total} := by decide +kernel',
          '  rw [← s]',
          '  exact assemble all_pages (by_marks (by decide +kernel)) cover','',
          f'theorem frequencies : Frequencies {t} {total} := verified.count','',f'end {name}']
    emit(name,out)


def main():
    for t in TYPES:
        result(t)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
