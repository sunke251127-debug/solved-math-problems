"""Order-ten tree 1. Assemble both oriented grids and discharge the
last finite completeness premise with the verified level-13 tables."""
from lean_cove_trays import (start,save,check,arr,batch,shifts,slices,combine)
from lean_cape_matrix import collision
from lean_capes import stock,turn,usable_ids
from lean_join import Hub,Posts


def emit(name,out):
    save('lean_cove_pages',name,out)


def keys():
    out=start('CoveJoin')+['namespace CoveKeys','']
    for a in range(len(slices())):
        X=batch(a)[3]
        val=[sum((x+43*y)**3 for x,y in row) for row in X]
        out += [f'def scores{a} : List ℤ := '+arr(map(str,val)),
                f'def ids{a} : List ℕ := '+arr(str(x) for x in range(shifts()[a],shifts()[a+1]))]
    for ref in ('scores','ids'):
        out+=['','def '+ref+' := '+' ++ '.join(f'{ref}{a}' for a in range(len(slices())))]
    out+=['','theorem score_keys : scores.Nodup := by',
          '  exact shifted_scores 3000000000 25 (by decide +kernel)','',
          'theorem id_keys : ids.Nodup := by',
          f'  rw [show ids=List.range {shifts()[-1]} by decide +kernel]',
          '  exact List.nodup_range','','end CoveKeys']
    emit('CoveKeys',out)


def ledger():
    seq=range(len(slices()))
    out=start('CoveKeys','CoveStock','CoveJoin',*[f'CoveDeck{a}' for a in seq])
    out+=['def addP12 : Stock := '+' ++ '.join(f'CoveLinks{a}.links' for a in seq),
          '','namespace CoveLedger','']
    for a in seq:
        out+=[f'theorem part{a} : PieceRows hubCells postA branchP12part{a} CoveLinks{a}.links',
              f'    CoveDeck{a}.panes CoveKeys.scores{a} CoveKeys.ids{a} :=',
              f'  ⟨CoveDeck{a}.wide,CoveDeck{a}.score_eq,CoveDeck{a}.index_eq⟩','']
    out+=['def panes := '+' ++ '.join(f'CoveDeck{a}.panes' for a in seq),'',
          'theorem ready : PieceRows hubCells postA branchP12 addP12 panes CoveKeys.scores CoveKeys.ids :=',
          '  '+combine([f'part{a}' for a in seq],'PieceRows.add'),'',
          'theorem good : Cart hubCells postA addP12 6 49 11 panes :=',
          '  ready.cart CoveKeys.score_keys CoveKeys.id_keys','','end CoveLedger']
    emit('CoveLedger',out)


def book(t):
    R=f'Quay2c0s{t}a6'
    s=Posts['ABC'[t]]
    Y=[turn(stock('6')[i],s) for i in usable_ids(Hub,s,stock('6'))]
    seq=range(len(slices()))
    d=sum(collision(False,batch(a)[3],Y)[0] for a in seq)
    n=f'CoveGrid{t}'
    out=start('CoveLedger',*[f'CoveMeet{a}' for a in seq])
    out += [f'namespace {n}','',
            f'theorem matrix : Charted false CoveLedger.panes {R}.panes {d} 0 :=',
            '  '+combine([f'CoveMeet{a}z{t}.matrix' for a in seq],'Charted.add'),'',
            f'theorem fixed : FixedOrder hubCells postA {R}.site := by',
            '  apply FixedOrder.check CapeBase2x0.turns','  decide +kernel','',
            f'def book : Part := ⟨(postA,{R}.site),layouts false hubCells CoveLedger.panes {R}.panes,',
            f'    tally {d} 0 Saddle.identity⟩','',
            'theorem checked : Listed (OfTree 1) 49 22 hubCells addP12 add6 book := by',
            '  refine primary_pair (p:=2) (a:=1) (f:=6) (h:=3)',
            f'    (n:=49) (m:=22) (i:=11) (j:=5) CapeBase2x0.center0x{t}',
            f'    CoveLedger.good {R}.good CapeBase2x0.sockets ?_ ?_ ?_ ?_ ?_',
            '    CoveLedger.ready.wide.flags rfl rfl matrix fixed ?_',
            '  all_goals decide +kernel','',f'end {n}']
    emit(n,out)
    return d


def main():
    keys()
    ledger()
    total=book(1)+book(2)
    assert total==33531
    out=start('CoveGrid1','CoveGrid2','CoveRoute','CoveMarked')
    out += ['namespace CovePage',
            'def casesAt : List Part := [CoveGrid1.book,CoveGrid2.book]',
            'def entry := page hubCells casesAt','',
            'theorem all_at : ∀ w ∈ casesAt, Listed (OfTree 1) 49 22 hubCells addP12 add6 w := by',
            '  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with rfl|rfl','  · exact CoveGrid1.checked','  · exact CoveGrid2.checked','',
            'theorem positive : VerifiedPage (OfTree 1) 51 24 entry := by',
            '  apply listed_page all_at CapeBase2x0.turns',
            '  unfold Different','  decide +kernel','',
            'theorem route (s : Seat) (h : s=postB ∨ s=postC) :',
            '    JoinsAt entry.stock hubCells postA s addP12 add6 := by',
            '  rcases h with rfl|rfl',
            '  · exact listed_cover all_at (List.mem_of_getElem? (i:=0) rfl)',
            '  · exact listed_cover all_at (List.mem_of_getElem? (i:=1) rfl)','',
            'def leaves := [entry]',
            'def family := leaves.flatMap Page.stock','',
            'theorem all_pages : ∀ p ∈ leaves, VerifiedPage (OfTree 1) 51 24 p := by',
            '  simpa [leaves] using positive','',
            'theorem assemble_one (lvl : Level 13 pool13) (rows : OnStock (Screen (stock bank6) 6) pool13) :',
            '    Result (OfTree 1) family ⟨33531,0,0,0⟩ := by',
            '  have s : total (leaves.map Page.score)=⟨33531,0,0,0⟩ := by decide +kernel',
            '  rw [← s]','  apply assemble all_pages (by simp [leaves])',
            '  apply Books.covers_one (U:=branchP12) (V:=addP12)',
            '    ⟨lvl,rows,allDozenMarks,CoveLedger.ready.wide.join⟩',
            '  simpa only [family,leaves,List.flatMap_cons,List.flatMap_nil,List.append_nil] using route','',
            'end CovePage']
    emit('CovePage',out)
    print(total,'classes')


if __name__=='__main__':
    check(main)
