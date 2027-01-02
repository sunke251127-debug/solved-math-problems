"""Emit the finite fee, incidence and split certificates for orders below 14."""
from lean_centre12 import OUTPUT, check
from lean_ledgers import seq, vec, word, emit
from lean_sections import row
from estuary import orders, rolls, screens, sufficient


def send(name,deps,k,body):
    name='Estuary'+name
    a=(f'namespace Estuary.K{k}\nopen Sections\n'
       'set_option maxRecDepth 28000\n\n'+body.strip()+f'\n\nend Estuary.K{k}')
    emit(name,deps,a,52000000)
    OUTPUT[name]=OUTPUT[name].replace('code/lean_ledgers.py','code/lean_estuary.py')
    return name


def ticket(L,M,u):
    m='none' if M is None else 'some '+word(M)
    return f'({word(L)},{m},{vec(u)})'


def stage(k):
    ps=list(rolls(k))
    data,logs,_,_=screens(k)
    h=(35*k-14)//4
    obs=sufficient(data)
    head='\n'.join('def p'+str(i)+' : Roll := '+seq(f'({x},{v})' for x,v in p)
                   for i,p in enumerate(ps))
    menu=seq((row(*a) for a in data),',\n   ')
    rs=seq('p'+str(i) for i in range(len(ps)))
    a=send('Table'+str(k),['EstuaryBridge'],k,f"""
{head}

def rows : List Capsule :=
  {menu}

def frames : List Frame := rows.map Prod.fst

def assays : List ℕ := {vec(obs)}

theorem candidates : possible {k}={rs} := by decide +kernel

theorem valid : ∀ u ∈ rows, Sound {k} {h} u := by decide +kernel

theorem separate : (rows.map (probe assays)).Nodup := by decide +kernel
""")
    cases=[]
    imports=[]
    def block(i,n):
        code=seq((ticket(*x) for x in logs[i,n]),',\n   ')
        return f"""
def tickets{i}n{n} : List Ticket :=
  {code}

theorem count{i}n{n} : accounts p{i} {n} tickets{i}n{n} := by decide +kernel

theorem near{i}n{n} : ∀ t ∈ tickets{i}n{n}, test frames (widths p{i}) t := by
  decide +kernel

theorem swept{i}n{n} : Cleared {k} frames p{i} {n} :=
  certified (by decide) count{i}n{n} near{i}n{n}
"""
    common=[]
    for i,p in enumerate(ps):
        for n in (0,1):
            if len(logs[i,n])>=30:
                imports.append(send(f'Batch{k}r{i}n{n}',[a],k,block(i,n)))
            else:
                common.append(block(i,n))
        cases.append(f'  · exact ⟨swept{i}n0,swept{i}n1⟩')
    match='  rcases m with '+'|'.join('rfl' for _ in ps)
    if len(ps)==1:match='  subst p'
    case_text='\n'.join(cases)
    return send('Order'+str(k),[a]+imports,k,'\n'.join(common)+f"""
theorem cover : Covers {k} frames := by
  apply completeness (by unfold Short;decide) candidates
  intro p m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
{match}
{case_text}

theorem known : Sufficient {k} assays ∧ Reconstructs {k} :=
  detectable (by decide) (formula {k}) cover valid separate
""")


def main():
    for k in orders:
        stage(k)


if __name__=='__main__':
    check(main)
