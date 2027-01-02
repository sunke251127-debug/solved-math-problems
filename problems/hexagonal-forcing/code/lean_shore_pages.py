"""Completeness, separation and stabilizer frequencies for the order-ten equal cuts."""
from lean_shore_trays import (pairs6, start, save, check, frame, sets, stem, bump, turn, port,
                              seat, arr)
from lean_catalogue8 import centers_list
from lean_shore_long import pairs30


def emit(n,out):
    save('lean_shore_pages',n,out)


def page(a,j,rows,amount,ref):
    n=f'ShorePage{a}c{j}'
    H,mod=frame(a,j)
    parts=[f'ShorePair{a}p{i}' for i,h,*_ in rows if j==h]
    out=start('ShoreSix',*parts)
    out += [f'namespace {n}',
            'def casesAt : List Part := '+arr(p+'.book' for p in parts),
            f'def entry := page {H} casesAt','',
            f'theorem all_at : ∀ w ∈ casesAt, Gauge.Checked (OfTree {a}) {amount} {amount} {H} {ref} {ref} w := by',
            '  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in parts)]
    out+=['  · exact '+p+'.checked' for p in parts]
    out+=['',f'theorem positive : VerifiedPage (OfTree {a}) {amount} {amount} entry := by',
          f'  apply make_page all_at ShoreSurvey{a}c{j}.turns',
          '  unfold Saddle.Split','  decide +kernel','']
    if a==30:
        out+=[f'theorem route : Books.LongRoute entry.stock {H} := by',
              f'  apply {mod}.cover','  intro p h',
              f'  simp only [{mod}.choices,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join('rfl' for _ in parts)]
        for i in range(len(parts)):
            out+=[f'  · exact cover_at all_at (List.mem_of_getElem? (i:={i}) rfl)']
        emit(n,out+['',f'end {n}'])
        return n
    assert a==6
    denied={}
    bad=[]
    for h,C,s,t,x,y,X,Y,cost in centers_list():
        if j!=h or cost!=2 or (X and Y):
            continue
        w,i,hand=(s,x,'L') if not X else (t,y,'R')
        bad.append((i,hand))
        if i in denied:
            continue
        R=[p for p in C if p not in port(*w)]
        codes=[bump(R,turn(L,w)) for L in sets()[8]]
        assert all(codes)
        denied[i]=True
        out+=[f'def blocked{i} : List Mark := '+arr(codes),
              f'theorem denied{i} : Accepts {H} {seat(w)} {ref} [] :=',
              f'  accepts_of blocked{i} (by decide +kernel)','']
    out+=[f'theorem joins : ∀ p ∈ {mod}.pairs, JoinsAt entry.stock {H} p.1 p.2 {ref} {ref} := by',
          '  intro p h',
          f'  simp only [{mod}.pairs,List.mem_cons,List.not_mem_nil,or_false] at h',
          '  rcases h with '+'|'.join('rfl' for _ in range(len(parts)+len(bad)))]
    for i,_ in enumerate(parts):
        out+=[f'  · exact cover_at all_at (List.mem_of_getElem? (i:={i}) rfl)']
    for i,hand in bad:
        out+=[f'  · exact JoinsAt.dead{hand} denied{i}']
    out+=['',f'theorem route : Route {ref} entry.stock {H} :=',
          f'  routed {mod}.identity_code Charge.Mid3{stem(j)}.checked {mod}.site {mod}.paired joins',
          '',f'end {n}']
    emit(n,out)
    return n


def roll(a,pages,amount,counts):
    name=f'ShoreTree{a}'
    out=start('ShoreCount',*pages,*(['Docks30c0','Docks30c2','Docks30c3'] if a==30 else []))
    out+=[f'namespace {name}','def leaves : List Page := '+arr(p+'.entry' for p in pages),
          'def family := leaves.flatMap Page.stock','',
          f'theorem all_pages : ∀ p ∈ leaves, VerifiedPage (OfTree {a}) {amount} {amount} p := by',
          '  intro p h','  simp only [leaves,List.mem_cons,List.not_mem_nil,or_false] at h',
          '  rcases h with '+'|'.join('rfl' for _ in pages)]
    out+=['  · exact '+p+'.positive' for p in pages]
    out+=['',f'theorem cover : ∀ A, OfTree {a} A → Within family A := by']
    if a==6:
        out+=['  apply Books.covers_six','  intro D h',
              '  simp only [Grow.matchList,bests3,or_assoc,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join('rfl' for _ in pages)]
    else:
        assert a==30
        out+=['  apply Books.covers_long','  intro D h',
              '  simp only [grid4,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with rfl|rfl|rfl|rfl|rfl|rfl']
    for j in range(5 if a==6 else 6):
        if a==30 and j not in (1,4,5):
            out+=[f'  · apply Docks30c{j}.cover','    simp [Docks30c'+str(j)+'.choices]']
        else:
            i=j if a==6 else [1,4,5].index(j)
            p=pages[i]
            out += [f'  · exact {p}.route.mono fun _ m => List.mem_flatMap.mpr',
                    f'      ⟨{p}.entry,List.mem_of_getElem? (i:={i}) rfl,m⟩']
    totals='⟨'+','.join(map(str,counts))+'⟩'
    out+=['',f'theorem verified : Result (OfTree {a}) family {totals} := by',
          f'  have s : total (leaves.map Page.score)={totals} := by decide +kernel',
          '  rw [← s]','  exact assemble all_pages (by_marks (by decide +kernel)) cover','',
          f'theorem frequencies : Frequencies {a} {totals} := verified.count',
          '',f'end {name}']
    emit(name,out)


def main():
    roll(6,[page(6,j,pairs6(),33,'addP8') for j in range(5)],33,[13398,261,0,85])
    roll(30,[page(30,j,pairs30(),37,'addW') for j in (1,4,5)],37,[72437,324,47,272])


if __name__=='__main__':
    check(main)
