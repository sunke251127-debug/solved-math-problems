"""Certify every surviving tree by an optimal grid and a few marked contacts."""
from collections import Counter,defaultdict
from itertools import product
from functools import lru_cache
from lean_banks import opt_order
from lean_spectra import instance,HEADER,END
from lean_junctions import connected,shelling,points
from lean_harbor_map import place
from lean_centre12 import OUTPUT,check
from lean_ledgers import seq,vec
from lean_estuary import send
from lean_sections import row
from estuary_examples import boards,live,orders
from estuary import sufficient
from side_signs import sides


def pack(n,imports,k,body):
    f=send(n,imports,k,body)
    OUTPUT[f]=OUTPUT[f].replace('code/lean_estuary.py','code/lean_estuary_examples.py')
    return f


@lru_cache(None)
def menu(k):
    return live(k)


def intro(k):
    data=menu(k)
    h=(35*k-14)//4
    tables='\n'.join(f'def target{i} : Capsule := {row(*z)}' for i,z in data.items())
    names=seq('target'+str(i) for i in data)
    obs=vec(sufficient(list(data.values())))
    return pack('Menu'+str(k),['EstuaryOrder'+str(k),'EstuaryMatch'],k,f"""
{tables}

def survivors := {names}

def tests : List ℕ := {obs}

theorem trim : survivors=narrow rows := by decide +kernel

theorem covers : Covers {k} (survivors.map Prod.fst) := by
  rw [trim]
  exact reduced (by unfold Short;decide) cover

theorem sound : ∀ b ∈ survivors, Sound {k} {h} b := by
  rw [trim]
  exact narrowed_sound valid

theorem distinct : (survivors.map (probe tests)).Nodup := by decide +kernel

theorem solves : Sufficient {k} tests :=
  (detectable (by decide) (formula {k}) covers sound distinct).1
""")


def requests(k,i):
    val={j:Counter(z[-1]) for j,z in menu(k).items()}
    r=val[i]
    opt=[]
    order=sorted(r)
    for ns in product(*(range(r[m]+1) if m!=2 else [0,r[m]] for m in order)):
        a=Counter(dict(zip(order,ns)))
        if sum(a<=v for v in val.values())==1:
            T=tuple(m for m in order for _ in range(a[m]))
            opt.append((sum(T)+10*len(T),T))
    return Counter(min(opt)[1])


def selected(T,k,i):
    P=defaultdict(set)
    bag=[]
    a=requests(k,i)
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
    return seq(out,',\n   ')


def example(k,i):
    tag=f'{k}r{i}'
    A=boards()[tag]
    u=min(x for x,y in A)-1
    v=min(y for x,y in A)-1
    T=shelling({(x-u,y-v) for x,y in A})
    assert all(0<x<32 and 0<y<32 for x,y in T)
    header=HEADER.replace('import SmallData\n','').replace('lean_spectra.py','lean_estuary_examples.py')
    head=header.replace('10000000','48000000').replace('12000','24000')
    name='EstuarySample'+tag
    label='lagoon'+tag
    sample,p,n=instance(label,T,choose_order=opt_order)
    assert p[k] and not any(p[:k])
    OUTPUT[name]=head+f'\ndef {label} : List Pt := {points(T)}\n'+sample+f"""
theorem {label}_optimal : Optimal {label}.toFinset {k} :=
  {label}_checked.best (by rw [formula];decide +kernel) (by decide +kernel)
"""+END
    bits=sum(1<<(64*(x+32)+(y+32)) for x,y in T)
    return pack('Sight'+tag,[name,'EstuaryMenu'+str(k)],k,f"""
open Grow

def views{i} : List View :=
  {selected(T,k,i)}

def bits{i} : ℕ := {hex(bits)}

theorem tested{i} : ∀ v ∈ views{i}, View.Test {label}.toFinset bits{i} v := by
  decide +kernel

theorem locates{i} {{D : World}} (e : D.A={label}.toFinset) : Realizes D target{i}.1 :=
  identify (by decide) (formula {k}) covers sound {label}_optimal
    (by decide +kernel) tested{i} (by decide +kernel) (by decide +kernel) e

theorem occurs{i} : Occurs {k} target{i} :=
  occurrence (by decide) {label}_optimal (fun _ e => locates{i} e)
""")


def group(k):
    intro(k)
    deps=[example(k,i) for i in menu(k)]
    logic='\n'.join(f'  · exact occurs{i}' for i in menu(k))
    split='  rcases m with '+'|'.join('rfl' for i in menu(k))
    if len(menu(k))==1:split='  subst b'
    return pack('Full'+str(k),deps,k,f"""
theorem occurs : ∀ b ∈ survivors, Occurs {k} b := by
  intro b m
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at m
{split}
{logic}
""")


def main():
    for k in orders:
        group(k)


if __name__=='__main__':
    check(main)
