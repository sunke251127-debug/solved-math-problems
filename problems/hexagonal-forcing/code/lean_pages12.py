"""Join the eight centre catalogues and prove the orbit totals at order twelve."""
from lean_centre12 import save, check, options, arr
from lean_matrix12 import name, scan, start


def menu(j):
    return f'Page12c{j}'


def review(mods,form,tag):
    if not mods:
        return [f'  simp [{form}]']
    return ['  intro p i',
            f'  simp only [{form},List.mem_cons,List.not_mem_nil,or_false] at i',
            '  rcases i with '+'|'.join(['rfl']*len(mods))]+[f'  · exact {m}.{tag}' for m in mods]


def center(j):
    h=f'best4_{j}'
    n=menu(j)
    fixed='Fixed4'+chr(65+j)
    ps=[name(j,u,v) for u,v in options(j)]
    out=start('Page12',scan(j),*ps)
    out+=[f'namespace {n}','open Charge','',
          'def steps : List Part := '+arr(p+'.book' for p in ps),'',
          f'theorem review : ∀ p ∈ steps, Verified {h} p := by']
    out+=review(ps,'steps','closed')
    out+=['',f'theorem markers : steps.map Part.seats=centreSeats12c{j} := by rfl','',
          f'def record := page {h} steps','',
          'theorem ready : Good record := by',
          f'  apply good_page (by simp [bests4]) review turns12c{j}',
          '  rw [markers]','  unfold Saddle.Split','  decide +kernel','',
          f'theorem cover : TwoSeats {h} {fixed}.sites addW record.stock := by',
          f'  apply pair_cover (G:=centreMoves12c{j}) review',
          f'  rw [markers]','  exact centrePairs12c'+str(j),'','end '+n]
    save('lean_pages12',n,out)


def main():
    for j in range(8):
        center(j)
    ps=[menu(j) for j in range(8)]
    out=start('Roster12','CenterMenu12',*ps)
    out+=['namespace Middle12','',
          'def pages : List Page := '+arr(p+'.record' for p in ps),'',
          'def archive := pages.flatMap Page.stock','',
          'theorem verified : ∀ p ∈ pages, Good p := by']
    out+=review(ps,'pages','ready')
    out+=['','theorem covered (A : Finset Pt) (a : Class12 .middle8 A) : Within archive A := by',
          '  refine World.cover_centre12']
    for j in range(8):
        out += [f'    (extend_page (W:=pages) (P:={ps[j]}.record) ?_ {ps[j]}.cover)']
    out+=['    a']
    for j in range(8):
        out+=['  · exact '+('List.mem_cons_of_mem _ ('*j)+'List.mem_cons_self ..'+')'*j]
    out+=['','theorem report : Complete archive ⟨114144,479,73,258⟩ := by',
          '  have s : total (pages.map Page.score)=⟨114144,479,73,258⟩ := by decide +kernel',
          '  rw [← s]','  exact complete12 verified (by decide +kernel) covered','',
          'end Middle12']
    save('lean_pages12','Middle12Data',out)


if __name__=='__main__':
    check(main)
