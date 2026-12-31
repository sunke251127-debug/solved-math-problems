"""The complete testing problem on all orders where the full profile suffices."""
from lean_centre12 import OUTPUT,check
from lean_ledgers import emit,vec
from canopy_tests import table,orders,extra,rows
from estuary_tests import table as earlier
from lean_estuary_tests import layer


def make(name,deps,body):
    name='Canopy'+name
    text='namespace Canopy.Recovery\nopen Estuary Estuary.Lagoon Sections\nset_option maxRecDepth 27000\n\n'
    body=body.replace('Enough family','Estuary.Lagoon.Enough family')
    emit(name,deps,text+body.strip()+'\n\nend Canopy.Recovery',76000000)
    OUTPUT[name]=OUTPUT[name].replace('lean_ledgers.py','lean_canopy_tests.py')
    return name


def branches(pad=2):
    opts=' ∨ '.join(f'k={k}' for k in orders)
    branch='|'.join('rfl' for _ in orders)
    sp=' '*pad
    return f'{sp}unfold Eligible Admissible at h\n{sp}rcases (show {opts} by omega) with {branch}'


def library():
    src='\n'.join(f'  | {k} => K{k}.rows' for k in extra)
    n=sum(len(rows(k)) for k in orders)
    make('Library',['CanopyKeys','EstuaryLibrary']+[f'CanopyMenu{k}' for k in extra],f"""
def atlasAt : ℕ → List Capsule
{src}
  | k => Estuary.Lagoon.book k

def domain := {vec(orders)}

def everything := series atlasAt domain

theorem membership (k : ℕ) : k ∈ domain ↔ Eligible k := by
  simp only [domain,List.mem_cons,List.not_mem_nil,or_false,Eligible,Admissible]
  omega

theorem total : everything.flatten.length={n} := by decide +kernel
""")


def truth():
    counts='\n'.join(f'  | {k} => {len(rows(k))}' for k in orders)
    cases='\n'.join(f'  · exact K{k}.catalog' if k in extra
                    else f'  · exact Estuary.Lagoon.catalog {k} (by unfold Band;decide)' for k in orders)
    make('Truth',['CanopyLibrary','EstuaryTruth']+[f'CanopyFull{k}' for k in extra],f"""
def amount : ℕ → ℕ
{counts}
  | _ => 0

theorem catalog_at (k : ℕ) (h : Eligible k) : Catalog k (atlasAt k) := by
{branches()}
{cases}

theorem tables : Survey atlasAt domain := ⟨membership,catalog_at⟩

theorem tree_count (k : ℕ) (h : Eligible k) : TreeCount k (amount k) := by
  have p := (catalog_at k h).size
  have e : (atlasAt k).length=amount k := by
{branches(4)} <;> decide +kernel
  exact e ▸ p

theorem profiles (k : ℕ) (h : Eligible k) : Represents k (sample (atlasAt k)) :=
  (catalog_at k h).exact_rows
""")


def check_layer(tag):
    if tag=='informed':goal=('everything','Informed','tables.informed')
    elif tag=='uninformed':goal=('[everything.flatten]','Uninformed','tables.unknown')
    else:goal=(f'[sample (atlasAt {tag})]',f'(Decodes {tag})',f'(single K{tag}.catalog).trans once.symm')
    return layer(tag,make=make,table=table,prefix='Canopy',goal=goal)


def main():
    library()
    truth()
    deps=[check_layer(k) for k in (*extra,'informed','uninformed')]
    menus={k:(table if k in extra else earlier)(k)[2] for k in orders}
    estimates='\n'.join(f'  | {k} => {len(menus[k][0])}' for k in orders)
    counts='\n'.join(f'  | {k} => {len(menus[k])}' for k in orders)
    proof='\n'.join('  · exact '+('' if k in extra else 'Estuary.Lagoon.')+f'O{k}.quantity' for k in orders)
    keys=''
    for tag in ('informed','uninformed'):
        P=tag.title()
        l=vec(table(tag)[2][0])
        keys+=f"""
theorem mandatory_{tag} (m : ℕ) : Required {P} 8 m ↔ m ∈ [2,24,37,59] := by
  have e : core {P}Tests.choices {l}=[2,24,37,59] := by decide +kernel
  rw [forced {P}Tests.optimal {P}Tests.costs (l:={l}) (by decide +kernel),e]
"""
    make('Fixed',deps+['EstuaryFixed'],f"""
def lengthAt : ℕ → ℕ
{estimates}
  | _ => 0

def numberAt : ℕ → ℕ
{counts}
  | _ => 0

theorem fixed (k : ℕ) (h : Eligible k) :
    TreeCount k (amount k) ∧ Finest (Decodes k) (lengthAt k) (numberAt k) := by
  refine ⟨tree_count k h,?_⟩
{branches()}
{proof}

theorem all_orders : Finest Informed 8 15 ∧ Finest Uninformed 8 11 :=
  ⟨InformedTests.quantity,UninformedTests.quantity⟩

theorem eight : Uninformed [2,20,24,29,37,46,59,72].toFinset :=
  ((UninformedTests.optimal _).mpr
    ⟨by decide +kernel,[2,20,24,29,37,46,59,72],by decide +kernel,rfl⟩).1
{keys}
""")


if __name__=='__main__':
    check(main)
