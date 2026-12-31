"""Check inductive enumeration, frame relabelings and separations for five orders."""
from lean_centre12 import OUTPUT, check
from lean_ledgers import seq,vec,word,emit
from lean_sections import row
from canopy import orders,compact,sufficient


def send(name,deps,k,body):
    name='Canopy'+name
    a=(f'namespace Canopy.K{k}\nopen Estuary Sections\n'
       'set_option maxRecDepth 24000\n\n'+body.strip()+f'\n\nend Canopy.K{k}')
    emit(name,deps,a,52000000)
    OUTPUT[name]=OUTPUT[name].replace('code/lean_ledgers.py','code/lean_canopy.py')
    return name


def show(w,L,M,u):
    return f'(({vec(w)},{word(L)}),{word(M)},{vec(u)})'


def stage(k):
    rows,moves=compact(k)
    h=(35*k-14)//4
    menu=seq((row(*a) for a in rows),',\n   ')
    assays=vec(sufficient(rows))
    idx='|'.join('rfl' for _ in rows)
    tb=send('Menu'+str(k),['CanopyCover'],k,f"""
def rows : List Capsule :=
  {menu}

def frames : List Frame := rows.map Prod.fst

def assays : List ℕ := {assays}

theorem valid : ∀ u ∈ rows, Sound {k} {h} u := by
  intro u h
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {idx}
  all_goals decide +kernel

theorem separate : (rows.map (probe assays)).Nodup := by decide +kernel
""")
    names=[]
    deps=[]
    proof='done0'
    for i,start in enumerate(range(0,len(moves),24)):
        U=moves[start:start+24]
        items=seq((show(*t) for t in U),',\n   ')
        names.append(f'part{i}')
        idx='|'.join('rfl' for _ in U)
        deps.append(send(f'Moves{k}r{i}',[tb],k,f"""
def part{i} : List Move :=
  {items}

theorem done{i} : ∀ t ∈ part{i}, correct frames t := by
  intro t h
  simp only [part{i},List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {idx}
  all_goals decide +kernel
"""))
        if i:proof=f'⟨{proof},done{i}⟩'
    total=' ++ '.join(names)
    combine=('  simp only [allSteps,List.forall_mem_append]\n' if len(names)>1 else '')+'  exact '+proof
    send(f'Order{k}',deps,k,f"""
def allSteps := {total}

theorem check_steps : ∀ t ∈ allSteps, correct frames t := by
{combine}

theorem complete : allSteps.map Prod.fst=generated {k} := by decide +kernel

theorem cover : Covers {k} frames :=
  covered (by decide) (by decide) complete check_steps

theorem known : Sufficient {k} assays ∧ Reconstructs {k} :=
  detectable (by decide) (formula {k}) cover valid separate
""")


def main():
    for k in orders:
        stage(k)


if __name__=='__main__':
    check(main)
