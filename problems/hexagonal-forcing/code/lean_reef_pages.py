"""List all pairs of positions and prove covering and separation in Lean."""
from lean_reef_panels import (entries, group, at, diagram, start, save, check, seat, arr,
                              mask, closed, left_mask, right_mask, hub, active)
from lean_reef_frames import (fee, ordered, ordered_hub, base, site3, all_tails, suffix)
from lean_pier_matrix import table


def emit(n,out):
    save('lean_reef_pages',n,out)


def pages(t,z):
    return f'ReefPage{t}c{z}'


def matrix(t,z,u,v):
    L=group(t,z,u,'6')
    R=group(t,z,v,'W')
    X=at(t,z,u,'6')[1]
    Y=at(t,z,v,'W')[1]
    if left_mask(X) and right_mask(Y):
        halo=[int(mask(closed(y)),16) for y in Y]
        n=sum(not (x&y) for x in [int(mask(w),16) for w in X] for y in halo)
        return n,[f'theorem matrix : Charted false {L}.panes {R}.panes {n} 0 :=',
                  f'  ⟨tight_all {L}.ink {R}.ink,by decide +kernel,by decide +kernel⟩','']
    return table(L+'.panes',R,X,Y)


def link(t,z,k,u,v):
    L=group(t,z,u,'6')
    R=group(t,z,v,'W')
    B=hub(t,z)
    H=B+'.shape'
    M=fee(t,z,u,v)
    name=f'ReefLink{t}c{z}k{k}'
    n,txt=matrix(t,z,u,v)
    out=start('ReefList',L,R,M)+[f'namespace {name}','']+txt
    out += [f'theorem fixed : FixedOrder {H} {L}.site {R}.site := by',
            f'  apply FixedOrder.check {B}.turns','  decide +kernel','',
            f'def book : Part := ⟨({L}.site,{R}.site),layouts false {H} {L}.panes {R}.panes,',
            f'    tally {n} 0 Saddle.identity⟩','',
            f'theorem checked : Swift.Detailed (OfTree {t}) 22 35 {H} add6 addW book :=',
            f'  Reef.list {M}.paid {L}.good {R}.good (by decide +kernel) (by decide +kernel)',
            f'    {M}.badge (by decide +kernel) matrix fixed','',f'end {name}']
    emit(name,out)
    return name,n


def cases(U,p):
    if not U:
        return [f'  simp [{p}]']
    return ['  intro w h',f'  simp only [{p},List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in U)]


def page(t,z):
    name=pages(t,z)
    B=hub(t,z)
    H=B+'.shape'
    C,S,P=diagram(t,z)
    deps=set()
    routes=[]
    parts=[]
    for k,(u,v) in enumerate(P):
        L=group(t,z,u,'6')
        R=group(t,z,v,'W')
        if not at(t,z,u,'6')[0]:
            deps.add(L)
            routes.append(f'JoinsAt.vacantL {L}.denied')
        elif not at(t,z,v,'W')[0]:
            deps.add(R)
            routes.append(f'JoinsAt.vacantR {R}.denied')
        else:
            routes.append(f'Swift.by_list all_at (List.mem_of_getElem? (i:={len(parts)}) rfl)')
            parts.append(link(t,z,k,u,v))
    out=start('ReefList','PierVoid',B,'Tails6','TailsW',*sorted(deps),*(h for h,_ in parts))
    out+=[f'namespace {name}','',
          'def casesAt : List Part := '+arr(h+'.book' for h,_ in parts),
          f'def entry := page {H} casesAt','',
          f'theorem all_at : ∀ w ∈ casesAt, Swift.Detailed (OfTree {t}) 22 35 {H} add6 addW w := by']
    out+=cases(parts,'casesAt')+['  · exact '+h+'.checked' for h,_ in parts]
    out+=['',f'theorem positive : Swift.ReadPage (OfTree {t}) 22 35 entry := by',
          f'  apply Swift.read_page all_at {B}.turns',
          '  unfold Different','  decide +kernel','']
    for k,((u,v),p) in enumerate(zip(P,routes)):
        out+=[f'theorem join{k} : JoinsAt entry.stock {H} {seat(S[u])} {seat(S[v])} add6 addW :=',
              '  '+p,'']
    if t==12:
        out+=[f'theorem route : Books.Reed.Venue add6 addW entry.stock 3 1 cells7x{z} := by',
              f'  apply {B}.cover']+cases(P,B+'.choices')
        out+=[f'  · exact join{k}' for k in range(len(P))]
    emit(name,out+['',f'end {name}'])
    return name,sum(n for _,n in parts),bool(parts)


def moment(D):
    return sum((a-x)**2+(b-y)**2+(a-x)*(b-y) for a,b in D for x,y in D)


def stacked(t,M):
    by={}
    for z,(p,_,s) in enumerate(M):
        if s:
            by.setdefault(moment(diagram(t,z)[0]),[]).append(p)
    U=sum(by.values(),[])
    ids=[]
    piles=[]
    out=[]
    for i,(m,B) in enumerate(by.items()):
        piles.append(f'({m},'+arr(h+'.entry' for h in B)+')')
        sub=f'ReefBunch{t}x{i}'
        if len(B)>1:
            print('Joint test',t,m,B)
        lines=start('ReefMoment',*B)+[f'namespace {sub}','']
        for p,g in enumerate(B):
            for q,h in enumerate(B):
                if p>=q:
                    continue
                lines.extend([f'theorem joint{p}x{q} : Reef.separate {g}.entry {h}.entry := by',
                              f'  apply Reef.cross {g}.all_at {h}.all_at (by decide +kernel)',
                              '  unfold Reef.tests','  decide +kernel',''])
        C=arr(h+'.entry' for h in B)
        lines += [f'theorem sound : Reef.Checked ({m},{C}) := by',
                  '  constructor',
                  '  · intro z k','    change z ∈ '+C+' at k',
                  '    simp only [List.mem_cons,List.not_mem_nil,or_false] at k',
                  '    rcases k with '+'|'.join('rfl' for _ in B)+(' <;> ' if len(B)>1 else '; ')+'decide +kernel',
                  '  change List.Pairwise Reef.separate '+C]
        for p,g in enumerate(B[:-1]):
            lines+=['  refine List.pairwise_cons.mpr ⟨?_,?_⟩',
                    '  · intro x v','    simp only [List.mem_cons,List.not_mem_nil,or_false] at v',
                    '    rcases v with '+'|'.join('rfl' for _ in B[p+1:])]
            lines+=['    · exact joint'+str(p)+'x'+str(q) for q in range(p+1,len(B))]
        lines+=['  simp','',f'end {sub}']
        emit(sub,lines)
        ids.append(sub)
    out += ['def batches : List Reef.Pile := '+arr(piles),'',
            'theorem tested : ∀ y ∈ batches, Reef.Checked y := by']
    out += cases(ids,'batches')+['  · exact '+g+'.sound' for g in ids]
    out += ['','theorem different : leaves.Pairwise Reef.separate :=',
            '  Reef.apart_stacks (U:=batches) rfl all_pages tested (by decide +kernel)','']
    return U,ids,out


def family(t):
    M=[page(t,z) for z in range(len(entries(t)))]
    n=sum(k for _,k,_ in M)
    assert n=={12:141698,24:55493}[t],(t,n,M)
    U,piles,proof=stacked(t,M)
    name=f'ReefRoll{t}'
    total=f'⟨{n},0,0,0⟩'
    out=start('ShoreCount',*piles,*(p for p,_,_ in M))
    out += [f'namespace {name}',
            'def leaves := '+arr(p+'.entry' for p in U),
            'def family := leaves.flatMap Page.stock','',
            f'theorem all_pages : ∀ p ∈ leaves, Swift.ReadPage (OfTree {t}) 22 35 p := by']
    out+=cases(U,'leaves')+['  · exact '+p+'.positive' for p in U]
    out+=['']+proof+[f'theorem amount : total (leaves.map Page.score)={total} := by decide +kernel','']
    for z,(p,k,active_page) in enumerate(M):
        out+=[f'theorem keep{z} : ∀ X ∈ {p}.entry.stock, X ∈ family :=']
        if active_page:
            i=U.index(p)
            out+=[f'  fun _ k => List.mem_flatMap.mpr ⟨{p}.entry,List.mem_of_getElem? (i:={i}) rfl,k⟩','']
        else:
            out+=['  fun _ k => (List.not_mem_nil k).elim','']
    emit(name,out+[f'end {name}'])
    print('Reef',t,'centres',len(M),'with parts',len(U),'classes',n)
    return n


def balconies(j):
    C,S,G,R=ordered(j)
    B=ordered_hub(j)
    name=f'ReefCover24c{j}'
    H=base(17,j)
    out=start('ReefRoll24',B)+[f'namespace {name}','open ReefRoll24','']
    for k,(v,u,a) in enumerate(R):
        out+=[f'theorem pass{k} : Reef.Balcony family {H} {site3(S,(v,u,a))} := by',
              '  intro W m e','  simp only [add2,List.mem_cons,List.not_mem_nil,or_false] at m',
              '  rcases m with '+'|'.join('rfl' for _ in all_tails(2))]
        for i in range(len(all_tails(2))):
            if i in suffix(j,a):
                z=entries(24).index((j,a,i))
                pos=diagram(24,z)[2].index((u,v))
                out += [f'  · exact {pages(24,z)}.join{pos}.mono keep{z}']
            else:
                out += [f'  · have d : ¬Apart ({H}.toFinset \\ (Seat.cap {seat(S[a])}).toFinset)',
                        f'        (turned {seat(S[a])} add2row{i}).toFinset := by',
                        '      unfold Apart','      decide +kernel','    exact (d e).elim']
        out+=['']
    out+=[f'theorem route : Reef.Route family {H} := by',f'  apply {B}.cover']
    out+=cases(R,B+'.positions')+[f'  · exact pass{k}' for k in range(len(R))]
    emit(name,out+['',f'end {name}'])
    return name


def result(t):
    n=family(t)
    T=f'⟨{n},0,0,0⟩'
    name=f'ShoreTree{t}'
    deps=[] if t==12 else [balconies(j) for j in range(5)]
    out=start(f'ReefWay{t}',f'ReefRoll{t}',*deps)
    out+=[f'namespace {name}',f'open ReefRoll{t}','',
          f'theorem cover : ∀ A, OfTree {t} A → Within family A := by',
          f'  apply Books.Reed.covers{t}']
    if t==12:
        for j in range(len(entries(t))):
            out+=[f'  refine OnStock.cons ({pages(t,j)}.route.mono keep{j}) ?_']
    else:
        out+=[f'  refine OnStock.cons {p}.route ?_' for p in deps]
    out+=['  exact OnStock.nil _','',
          f'theorem verified : Result (OfTree {t}) family {T} := by',
          '  rw [← amount]',
          '  exact Reef.catalogue all_pages different cover','',
          f'theorem frequencies : Frequencies {t} {T} := verified.count','',f'end {name}']
    emit(name,out)


def main():
    result(12)
    result(24)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
