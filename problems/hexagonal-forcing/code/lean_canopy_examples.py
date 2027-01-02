"""Replay the 49 geometric witnesses, including their directed side certificates."""
from collections import Counter,defaultdict
from functools import lru_cache
from canopy_examples import boards,prepare
from canopy import compact,orders
from lean_spectra import mesh_body,row
from lean_junctions import slices,points,connected,header,END
from lean_harbor_map import place
from lean_canopy import send
from lean_centre12 import OUTPUT,check
from lean_ledgers import seq
from lean_sections import row as capsule
from side_signs import sides


@lru_cache(None)
def menu(k):
    return compact(k)[0]


def want(k,i):
    # To eliminate competitor c, it suffices to observe one more side
    # of size m than c has. Minimize the total size of the supplied lists.
    val=[Counter(v) for w,L,g,v in menu(k)]
    r=val[i]
    candidates=[]
    for m,n in sorted(r.items()):
        for t in sorted({z[m]+1 for z in val if z[m]<n}):
            elim=sum(1<<j for j,z in enumerate(val) if z[m]<t)
            candidates.append((m,t,elim))

    @lru_cache(None)
    def solve(j,mask):
        if not mask:return (0,())
        if j==len(candidates):return (10**9,())
        m,t,g=candidates[j]
        skip=solve(j+1,mask)
        if not (g&mask):return skip
        pos=j+1
        while pos<len(candidates) and candidates[pos][0]==m:pos+=1
        cost,L=solve(pos,mask&~g)
        return min(skip,(cost+t*(m+20),(m,)*t+L))

    score,V=solve(0,((1<<len(val))-1)^(1<<i))
    assert score<10**9 and V
    u=Counter(V)
    assert [j for j,z in enumerate(val) if u<=z]==[i]
    return u


def selected(T,k,i):
    P=defaultdict(set)
    bag=[]
    a=want(k,i)
    for _,X,p,U in sides(set(T)):
        P[X].add(p)
        bag.append((len(U),min(X),p,X,U))
    out=[]
    for m,_,p,X,U in sorted(bag):
        if a[m]>0:
            a[m]-=1
            tile,move=place(X,P[X])
            out.append(f'⟨{tile},{move},{p},{points(connected(U))}⟩')
    assert not +a
    return out


def put(name,imports,scope,text):
    assert name not in OUTPUT
    start=(header('\nimport '.join(imports))
           .replace('lean_junctions.py','lean_canopy_examples.py')
           .replace('24000000','58000000').replace('15000','27000'))
    OUTPUT[name]=start+f'\nnamespace {scope}\n'+text.strip()+f'\n\nend {scope}\n'+END
    return name


def sample(k,i):
    tag=f'{k}r{i}'
    scope='Grove'+tag
    label='CanopyGrid'+tag
    T,sizes,F,bins,dag=prepare(k,boards()[tag])
    h,n,m,d,width=sizes
    body=mesh_body(scope,sizes,F).split(f'namespace {scope}\n')[1]
    body=body.replace('digit ','slot9 ').replace('pick ','read9 ')
    data="""def slot9 (n i : ℕ) : ℕ := (n >>> (9*i)) % 512
def read9 (m n i : ℕ) : Fin (m+1) := ⟨slot9 n i % (m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
""" + body+f"""
def layout : List Pt := {points(T)}
def distribution : Poly := {bins}
"""
    chunks=[]
    for j,r in enumerate(range(0,len(dag),48)):
        part=f'states{j}'
        chunks.append(part)
        data+=f'def {part} : List (Row {m}) := '+seq(map(row,dag[r:r+48]),',\n  ')+'\n'
    data+=f'def states : List (Row {m}) := '+' ++ '.join(chunks)+'\n'
    put(label,['SpectrumCheck','TrineSlices'],scope,data+"""
theorem cell_list : mesh.lists layout := by
  unfold Layout.lists
  decide +kernel

theorem shell : mesh.Correct := by
  unfold Layout.Correct
  decide +kernel

theorem verified : mesh.Good := by
  constructor
  · unfold Mesh.Verified
    decide +kernel
  · unfold QuotientData.Paths
    decide +kernel
  · unfold QuotientData.Project
    decide +kernel
  · unfold QuotientData.Exact
    decide +kernel
""")
    law=put('CanopyLaw'+tag,[label],scope,slices('states',len(dag))+f"""
theorem ordered : order.legal := by
  unfold Matrix.legal
  decide +kernel

theorem accounted : mesh.links.accounts order nextStep := by
  unfold Links.accounts
  decide +kernel

theorem report : Report layout {h} distribution :=
  validate mesh order nextStep states (by decide) cell_list shell verified ordered accounted
    (order.certify_assembled (by decide +kernel) states_complete) (by decide +kernel)

theorem optimal : Optimal layout.toFinset {k} :=
  report.best (by rw [formula];decide +kernel) (by decide +kernel)
""")
    v=selected(T,k,i)
    views=seq(v,',\n   ')
    split=('  rcases h with '+'|'.join('rfl' for _ in v)) if len(v)>1 else '  subst x'
    bits=sum(1<<(64*(x+32)+(y+32)) for x,y in T)
    name=send('Seen'+tag,[law,'CanopyOrder'+str(k),'CanopyAudit'],k,f"""
open Grow.{scope}

def target{i} : Capsule := {capsule(*menu(k)[i])}

def views{i} : List Estuary.View :=
  {views}

def bits{i} : ℕ := {hex(bits)}

theorem tested{i} : ∀ x ∈ views{i}, ready bits{i} x := by
  intro x h
  simp only [views{i},List.mem_cons,List.not_mem_nil,or_false] at h
{split}
  all_goals decide +kernel

theorem seen{i} : Occurs {k} target{i} :=
  found (by decide) (formula {k}) cover valid optimal
    (by decide +kernel) tested{i} (by decide +kernel) (by decide +kernel)
""")
    return name


def group(k):
    deps=[sample(k,i) for i in range(len(menu(k)))]
    split='|'.join('rfl' for _ in deps)
    logic='\n'.join(f'  · exact seen{i}' for i in range(len(deps)))
    send('Full'+str(k),deps,k,f"""
theorem occurs : ∀ b ∈ rows, Occurs {k} b := by
  intro b m
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with {split}
{logic}

theorem catalog : Catalog {k} rows :=
  ⟨by decide,cover,by rw [formula];exact valid,occurs,assays,separate⟩

theorem exact_trees : TreeCount {k} {len(deps)} := catalog.size
""")


def main():
    for k in orders:group(k)
    for f in OUTPUT:
        OUTPUT[f]=OUTPUT[f].replace('code/lean_canopy.py','code/lean_canopy_examples.py')


if __name__=='__main__':
    check(main)
