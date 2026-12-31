"""Completeness and exact census for the three unequal ordered pairs."""
from lean_capes import start, save, check, basis, place_name, model, setting, arr
from lean_cape_trays import dimensions
from lean_cape_pages import light, ledger, bundle, union
from lean_pier_matrix import verify


def emit(name,out):
    save('lean_pier_pages',name,out)


def page(a,j):
    H=basis(a,j)
    mo=place_name(a,j)
    name=f'Sail{a}c{j}'
    deps,parts,calls,total=verify(a,j)
    q,c,l,r,_=model(a)
    d,e=dimensions(l)[1]+2,dimensions(r)[1]+2
    out=start('SailLight','PierVoid','PierCost',*deps)
    out += [f'namespace {name}','']
    value=None
    if parts:
        value=light(setting(a,j)[0])
        out += ['def casesAt : List Part := '+arr(p+'.book' for p in parts),
                f'def entry := page {H} casesAt','',
                f'theorem all_at : ∀ w ∈ casesAt, Listed (OfTree {a}) {d-2} {e-2} {H} add{l} add{r} w := by',
                '  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
                '  rcases h with '+'|'.join('rfl' for _ in parts)]
        out+=['  · exact '+p+'.checked' for p in parts]
        out+=['',f'theorem positive : VerifiedPage (OfTree {a}) {d} {e} entry := by',
              f'  apply listed_page all_at {mo}.turns',
              '  unfold Different','  decide +kernel','',
              f'theorem gleam : Gleam [entry] [{value}] := by',
              '  unfold Gleam','  decide +kernel','']
    if a==2:
        assert len(calls)==2 and len(parts)==2
        out+=['theorem route (s : Seat) (h : s=postB ∨ s=postC) :',
              '    JoinsAt entry.stock hubCells postA s addP8 addP10 := by',
              '  rcases h with rfl|rfl','  · exact '+calls[0],'  · exact '+calls[1],'','end '+name]
        emit(name,out)
        return name,value,[total,0,0,0]
    fields=f'{mo}.choices,'+(f'NineBaseSE{j}.choices,' if a==3 else '')
    out += [f'theorem route : Books.Venue add{l} add{r} '+('entry.stock' if parts else '[]')+f' {c} {H} := by',
            f'  apply {mo}.cover']
    if calls:
        out+=['  intro p h',f'  simp only [{fields}List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join('rfl' for _ in calls)]
        out+=['  · exact '+w for w in calls]
    else:
        out+=['  simp ['+mo+'.choices]']
    out+=['',f'theorem ready : {ledger(a)} [{H}] '+('[entry]' if parts else '[]')+' :=',
          '  '+('Ledger.sole positive route' if parts else 'Ledger.empty route'),'',
          'end '+name]
    emit(name,out)
    return name,value,[total,0,0,0]



def second():
    name,value,counts=page(2,0)
    out=start(name)
    tag='⟨'+','.join(map(str,counts))+'⟩'
    out+=['namespace ShoreTree2',
          'def leaves := [Sail2c0.entry]',
          'def family := leaves.flatMap Page.stock','',
          'theorem all_pages : ∀ p ∈ leaves, VerifiedPage (OfTree 2) 33 42 p := by',
          '  simpa [leaves] using Sail2c0.positive','',
          'theorem cover : ∀ A, OfTree 2 A → Within family A := by',
          '  apply Books.covers_two',
          '  simpa only [family,leaves,List.flatMap_cons,List.flatMap_nil,List.append_nil] using Sail2c0.route','',
          f'theorem verified : Result (OfTree 2) family {tag} := by',
          f'  have s : total (leaves.map Page.score)={tag} := by decide +kernel',
          '  rw [← s]','  exact assemble all_pages (by simp [leaves]) cover','',
          f'theorem frequencies : Frequencies 2 {tag} := verified.count','',
          'end ShoreTree2']
    emit('ShoreTree2',out)
    print('Tree 2',counts)
    return counts


def run(a):
    rows=[page(a,j) for j in range(len(model(a)[4]))]
    weights=[p for _,p,_ in rows if p is not None]
    assert len(set(weights))==len(weights)
    counts=list(map(sum,zip(*(r for _,_,r in rows))))
    print('Tree',a,'centres',len(weights),'counts',counts)
    boxes=[bundle(a,j,rows[j:j+12]) for j in range(0,len(rows),12)]
    union(a,boxes,counts)
    return counts


def main():
    assert second()==[22464,0,0,0]
    assert run(3)==[33872,0,0,0]
    assert run(5)==[38943,0,0,0]


if __name__=='__main__':
    check(main)
