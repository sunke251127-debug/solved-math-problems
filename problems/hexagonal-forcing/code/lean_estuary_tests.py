"""Exact profile counts and optimal fixed tests over arbitrary natural indices."""
from lean_centre12 import OUTPUT,check
from lean_ledgers import emit,vec,seq
from estuary_tests import orders,table,rows,prune

other=[k for k in orders if k!=10]


def make(name,deps,body):
    name='Estuary'+name
    text='namespace Estuary.Lagoon\nopen Sections\nset_option maxRecDepth 24000\n\n'
    emit(name,deps,text+body.strip()+'\n\nend Estuary.Lagoon',64000000)
    OUTPUT[name]=OUTPUT[name].replace('lean_ledgers.py','lean_estuary_tests.py')
    return name


def library():
    src='\n'.join(f'  | {k} => K{k}.survivors' for k in other)
    make('Library',['EstuaryWidth','EstuaryTen']+[f'EstuaryMenu{k}' for k in other],f"""
def book : ℕ → List Capsule
{src}
  | 10 => album
  | _ => []

def orders := {vec(orders)}

def group := series book orders

theorem indices (k : ℕ) : k ∈ orders ↔ Band k := by
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false,Band]
  omega

theorem total : group.flatten.length=85 := by decide +kernel
""")


def split():
    opts=' ∨ '.join(f'k={k}' for k in orders)
    branch='|'.join('rfl' for _ in orders)
    return f'  unfold Band at h\n  rcases (show {opts} by omega) with {branch}'


def truth():
    codes=[]
    for k in orders:
        if k==10:
            codes.append('  · exact ten_catalog')
        else:
            codes.append(f'  · exact ⟨by decide,K{k}.covers,by rw [formula];exact K{k}.sound,\n'
                         f'      K{k}.occurs,K{k}.tests,K{k}.distinct⟩')
    cases='\n'.join(codes)
    counts='\n'.join(f'  | {k} => {len(rows(k))}' for k in orders)
    make('Truth',['EstuaryLibrary']+[f'EstuaryFull{k}' for k in other],f"""
def types : ℕ → ℕ
{counts}
  | _ => 0

theorem catalog (k : ℕ) (h : Band k) : Catalog k (book k) := by
{split()}
{cases}

theorem all_tables : Tables book orders := ⟨indices,catalog⟩

theorem type_count (k : ℕ) (h : Band k) : TreeCount k (types k) := by
  have p := (catalog k h).size
  have e : (book k).length=types k := by
{split().replace('  ','    ')} <;> decide +kernel
  exact e ▸ p

theorem all_profiles (k : ℕ) (h : Band k) : Represents k (sample (book k)) :=
  (catalog k h).exact_rows
""")


def layer(tag, *, make=make, table=table, prefix='Estuary', goal=None):
    d,red,sol=table(tag)
    W=prune(red,sol)
    sub='O'+str(tag) if isinstance(tag,int) else tag.title()+'Tests'
    n=len(sol[0])
    if goal is not None:
        V,target,cast=goal
    elif tag=='portable':
        V='group'
        target='Portable'
        cast='known all_tables'
    elif tag=='blind':
        V='[group.flatten]'
        target='Blind'
        cast='(unknown all_tables).trans once.symm'
    else:
        V=f'[sample (book {tag})]'
        target=f'(Decodes {tag})'
        cast=f'(single (catalog {tag} (by unfold Band;decide))).trans once.symm'
    choices=seq((vec(x) for x in sol),',\n   ')
    data=seq((f'({vec(d[S][0])},{vec(d[S][1])},{vec(sorted(S))})' for S in W),',\n   ')
    datafile=make('List'+sub,[prefix+'Library'],f"""
namespace {sub}

def family : List Tests := {V}

def choices : Tests :=
  {choices}

def witnesses : List Trial :=
  {data}

theorem count : (menuSet choices).card={len(sol)} := by decide +kernel

theorem costs : ∀ t ∈ choices, t.toFinset.card={n} := by decide +kernel

end {sub}
""")
    def prove(what,proposition):
        return make(what+sub,[datafile],f"""
namespace {sub}

theorem check{what} : {proposition} := by
  decide +kernel

end {sub}
""")
    deps=[prove('Witness','∀ t ∈ witnesses, ProofPair family t'),
          prove('Lower',f'∀ z ∈ search {n} (demands witnesses), Found choices z'),
          prove('Upper',f'∀ z ∈ choices, Enough family {n} z')]
    if tag in ('blind','portable') or (goal and len(sol)>8):
        verify=('  intro z h\n  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at h\n'
                '  rcases h with '+'|'.join('rfl' for _ in sol)+'\n  all_goals decide +kernel')
        OUTPUT[deps[-1]]=OUTPUT[deps[-1]].replace('  decide +kernel',verify)
    if len(sol)<=8 and tag!=10:
        body=OUTPUT[datafile]
        for dep in deps:
            t=OUTPUT.pop(dep)
            body=body.replace('end '+sub,t[t.index('theorem check'):t.index('end '+sub)]+'end '+sub)
        OUTPUT[datafile]=body
        deps=[datafile]
    return make('Optimal'+sub,[prefix+'Truth']+deps,f"""
namespace {sub}

theorem optimal : Optimum {target} {n} choices :=
  rephrase (determine checkWitness checkLower checkUpper) (fun _ => {cast})

theorem quantity : Finest {target} {n} {len(sol)} :=
  number_optimal (l:={vec(sol[0])}) optimal (by decide +kernel) (by decide +kernel) count costs

end {sub}
""")


def main():
    library()
    truth()
    groups=[layer(k) for k in (*orders,'portable','blind')]
    estimates='\n'.join(f'  | {k} => {len(table(k)[2][0])}' for k in orders)
    counts='\n'.join(f'  | {k} => {len(table(k)[2])}' for k in orders)
    proof='\n'.join(f'  · exact O{k}.quantity' for k in orders)
    make('Fixed',groups,f"""
def width : ℕ → ℕ
{estimates}
  | _ => 0

def multiplicity : ℕ → ℕ
{counts}
  | _ => 0

theorem fixed (k : ℕ) (h : Band k) :
    TreeCount k (types k) ∧ Finest (Decodes k) (width k) (multiplicity k) := by
  refine ⟨type_count k h,?_⟩
{split()}
{proof}

theorem eight : Finest Portable 8 28 ∧ Finest Blind 8 16 :=
  ⟨PortableTests.quantity,BlindTests.quantity⟩

theorem universal : Blind [2,7,24,42,51,59,68,77].toFinset :=
  ((BlindTests.optimal _).mpr ⟨by decide +kernel,[2,7,24,42,51,59,68,77],by decide +kernel,rfl⟩).1
""")


if __name__=='__main__':
    check(main)
