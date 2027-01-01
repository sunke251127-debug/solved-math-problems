"""Kernel certificates for finite branching configurations."""
import argparse
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent/'code'))
from lean_radial import file, sample, record, OUTPUT
from garden import BOARD, pins


def stand(n, k, A, Q):
    name = 'Rook'+n
    sample(n, k, A, Q, fixed=True)
    cases = '|'.join('rfl' for _ in Q)
    text = f'''
namespace {name}

theorem parked : Park base.toFinset places {k} := by
  refine ⟨supported, by decide, ?_, ?_, ?_⟩
  · rw [(main_result.2.2 _ (by decide)).1]
    decide +kernel
  · intro g h
    simp only [places,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with {cases}
    all_goals
      unfold baseAt Bare
      decide +kernel
  unfold places apartPorts Apart Adj
  decide +kernel

end {name}
'''
    file(name+'Stand', name+'Tips TwigPark', text, 72000000)
    record(n, k, A, Q, fixed=True)



from itertools import product
from five_arms import form
from garden import PORTS, POSES, SOCK, S, O, action
from lean_radial import screen
from lean_junctions import points


def bays():
    return [[g]+(list(W[d:]) if i==0 else [])
            for d,W in zip(PORTS,POSES) for i,g in enumerate(W[:d])]


def shield(A,B):
    best=(len(A)+1,None)
    for u in sorted(product(range(-5,6),repeat=2),key=lambda v:sum(map(abs,v))):
        if u==O:continue
        h=max(abs(u[0]),abs(u[1]),abs(u[0]-u[1]))
        H=min(form(p,u) for p in B)
        Z=sorted(p for p in A if H-h<=form(p,u))
        if len(Z)<best[0]:best=(len(Z),(Z,u,H,h))
        if not Z:break
    return best[1]


def land(M):
    return set().union(*(action(S,g) for g in M))


def firewall(A,B,allow_reverse=False):
    W,u,H,h=shield(A,B)
    reverse=''
    if allow_reverse and W:
        R=shield(B,A)
        if len(R[0]) < len(W):
            A,B=B,A
            W,u,H,h=R
            reverse='  apply Apart.symm\n'
    sep=screen((u, max(form(p,u) for p in A-set(W)),H,h))
    if not W:
        return reverse+'  apply Screen.still\n  exact '+sep+'\n'
    return reverse+f'''  apply fence (K:=({points(W)} : List Pt).toFinset)
  · exact {sep}
  · unfold Apart Adj
    decide +kernel
'''


def border():
    U=bays()
    assert pins==[w[0] for w in U]
    def pack(n,deps,body):
        file('RookYard'+n,deps,'namespace RookYard\n\n'+body+'\nend RookYard',72000000)
    L=len(U)
    ids=range(L)
    widths={1:(1,0,0), 3:(2,1,0), 6:(1,0,0), 8:(2,0,1)}
    text=''
    for i,w in enumerate(U):
        p=widths.get(i,(0,0,0))
        assert len(w)==1+sum(p)
        text+=f'def bay{i} : Bay := ⟨g{i},awning g{i} {p[0]} {p[1]} {p[2]}⟩\n'
    text+='def lots : List Bay := ['+','.join('bay'+str(i) for i in ids)+']\n'
    pack('Bays','RookYard TwigAwning TwigReserve',text)
    parts=['' for _ in range(6)]
    for i,w in enumerate(U):
        parts[i%6]+=f'''
theorem vacant{i} : freeAt base.toFinset g{i} bay{i}.cells := by
  unfold freeAt
'''+firewall(BOARD-action(SOCK,w[0]),land(w))
        for j in range(i+1,L):
            parts[(i+j)%6]+=f'''
theorem split{i}_{j} : parted bay{i} bay{j} := by
  unfold parted
'''+firewall(land(w),land(U[j]),True)
    for i,text in enumerate(parts):
        pack('Fence'+str(i),'RookYardBays',text)
    text='''theorem grid : Grid base.toFinset lots := by
  constructor
  · intro b m
    simp only [lots,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with '''+'|'.join('rfl' for _ in ids)+'\n'
    text+=''.join(f'    · exact vacant{i}\n' for i in ids)+'  unfold lots\n'
    for i in range(L-1):
        js=range(i+1,L)
        split='rcases m with '+'|'.join('rfl' for _ in js) if len(js)>1 else 'subst b'
        text+=f'''  refine List.pairwise_cons.mpr ⟨?_,?_⟩
  · intro b m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    {split}
'''
        for j in js:
            text+=('    · ' if len(js)>1 else '    ')+f'exact split{i}_{j}\n'
    pack('Grid',' '.join('RookYardFence'+str(i) for i in range(len(parts))),text+'  simp\n')



def press(name, counts, order=(0,1,2,3,4), lots='lots', finish='produce_here'):
    """Derive a reusable equality of gauges. Only actual measurements enter the proof."""
    r = 'Rook'+name
    N = sum(counts)
    U = [f'u{j}' for j in range(N)]
    ns = ' '.join(U)
    ids = tuple(range(N))
    parts = [tuple(range(sum(counts[:i]),sum(counts[:i+1]))) for i in range(5)]
    P = [parts[i] for i in order]
    W = ['x','y','(x+y)','z','(x+z)']
    V = '['+','.join(U)+']'
    coeff = ['+'.join([U[j] for j in group]+['1']) for group in P]
    terms = ' '.join(f'({a} : {b}={w})' for a,b,w in zip('abcde',coeff,W))
    terms = terms.replace(') (c :',')\n    (c :')
    def opp(X):
        return tuple(i for i in ids if i not in X)
    def val(m, J):
        return '+'.join([str(m)]+['35*'+U[j] for j in J])
    def control(m):
        return 't {'+','.join(m)+'}'
    def d2(j,A,B,C,D):
        return f'''  have r{j} : {control([A,B])}=twin (cells n) ({C}) t := by
    unfold twin
    rw [show {A}=2+({C}) by unfold total at f;omega,
      show {B}=2+(cells n-({D})) by unfold total at f;unfold cells;omega]
'''
    def d3(j,G,K,L,M):
        A = val(72,tuple(sorted(G+K)))
        Y = [(opp(G),L),(opp(K),M)]
        B,C=[val(156,H[0]) for H in sorted(Y)]
        code=f'''  have r{j} : {control([A,B,C])}=tern (cells n) {L} {M} t := by
    unfold tern
'''
        back=Y[0][0]>Y[1][0]
        if back:
            code+=f'''    rw [show ({{{A},{B},{C}}} : Multiset ℕ)={{{A},{C},{B}}} from
      congrArg (Multiset.cons ({A})) (Multiset.cons_swap ({B}) ({C}) 0)]
'''
            B,C=C,B
        return code+f'''    rw [show {A}=2+35*({L}+{M}) by omega,
      show {B}=2+(cells n-35*{L}) by unfold total at f;unfold cells;omega,
      show {C}=2+(cells n-35*{M}) by unfold total at f;unfold cells;omega]
'''
    rules=''
    for j,(G,w) in enumerate(zip(P,W)):
        A,B=val(24,G),val(169,opp(G))
        b=f'22+35*({w}-1)'
        rules+=d2(j,A,B,b,b)
    rules+=d2(5,val(37,P[4]),val(156,opp(P[4])),'35*(x+z)','35*(x+z)')
    rules+=d3(6,P[0],P[1],W[0],W[1])+d3(7,P[2],P[3],W[2],W[3])
    vals=' '.join(f'(35*{u})' for u in U)
    ns0 = f'''namespace Hex.Honey.Forests.{name}
open Finset World Grow.Rooms Shores Harbors Shores.Five Radial Radial.{r}
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

variable {{n x y z {ns} : ℕ}} {{R : Multiset ℕ}}'''
    text = f'''import {r}Signal
import BoughRead
import TwigResult

/-! The eight surviving observations on the {N}-port base. -/
{ns0}

theorem calibration {terms}
    (f : n=total x y z) (t : Gauge) :
    value base.toFinset (notices places {V}) t + {N}*t {{2}} =
      chargeRoot (cells n) x y z t + dues {V} t := by
  have q := readout {vals} t
  change value base.toFinset (notices places {V}) t=_ at q
{rules}  simp only [dues,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,chargeRoot]
  omega

end Hex.Honey.Forests.{name}
'''
    OUTPUT['Bough'+name+'Press']=text
    OUTPUT['Bough'+name+'Realize']=f'''import Bough{name}Press
import {r}Grid

/-! The code below depends on the checked simultaneous clearance of the reservations. -/
{ns0}

theorem {finish} (m : Request {lots} {V} R)
    {terms} (f : n=total x y z) :
    Produced n x y z R := by
  obtain ⟨B,p,r⟩ := m.perform grid parked
  have g := f
  unfold total at g
  have h : 189+35*({V} : List ℕ).sum=cells n := by
    simp only [List.sum_cons,List.sum_nil,cells]
    omega
  have k : 22+4*({V} : List ℕ).sum=degree n := by
    simp only [List.sum_cons,List.sum_nil,degree]
    omega
  rw [k] at p
  refine produce p (by omega) ?_
  intro t lt
  have u := r t lt
  rw [show base.toFinset.card=189 by rw [parked.size,formula];decide,
    h,show {lots}.map Bay.port=places from rfl,show {V}.length={N} from rfl,
    calibration a b c d e f] at u
  omega

end Hex.Honey.Forests.{name}
'''



def order_rules(label,counts,offers,order=(0,1,2,3,4),name=None):
    if name is None:
        name=label
    top=f'''namespace Hex.Honey.Forests.{label}
open Radial Radial.Rook{name} Shores.Five
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4800000
'''
    X=['x','y','(x+y)','z','(x+z)']
    proof=''
    defs=''
    caps=''
    for k,i in enumerate(order):
        d=counts[i]
        ids=range(sum(counts[:i]),sum(counts[:i+1]))
        J='['+','.join('bay'+str(j) for j in ids)+']'
        rules=' '.join('('+offers[j]+')'for j in ids)
        service=f'serves{d+1} '+rules if d else 'serves_one []'
        defs+=f'\ntheorem group{k} : Serves {J} {d+1} :=\n  {service}\n'
        caps+=f' (h{k} : {X[k]}≤{d+1})'
        names=','.join('u'+str(j) for j in ids)+(',' if d else '')
        proof+=f'  obtain ⟨{names}r{k},e{k}⟩ := (group{k} _ h{k} _ p{k}).cut{d}\n'
    sig=''.join(f' A{i} p{i}' for i in range(5))
    s=[order.index(i)for i in range(5)]
    seq='r'+str(s[-1])
    tree='↑A'+str(s[-1])
    for i in s[:-1][::-1]:
        seq=f'r{i}.append ({seq})'
        tree=f'((↑A{i} : Multiset ℕ)+{tree})'
    V='['+','.join(f'u{i}' for i in range(sum(counts)))+']'
    proof+=f'  have w : Request lots {V} {tree} :=\n    {seq}\n'
    if s!=list(range(5)):
        proof+=f'''  have h : {tree}=(↑A0 : Multiset ℕ)+(↑A1+(↑A2+(↑A3+↑A4))) := by
    ac_rfl
  rw [h] at w
'''
    proof+='  exact produce_here w e0 e1 e2 e3 e4 f\n'
    OUTPUT['Bough'+label+'Order']=f'''import Bough{label}Realize
import BoughMenu
import TwigFour
import TwigServeFive

/-! Realize every independent selection in the five bounded menu groups. -/
{top}
{defs}
theorem supports {{n x y z : ℕ}}{caps}
    (f : n=total x y z) : Provides n x y z := by
  intro{sig}
{proof}
end Hex.Honey.Forests.{label}
'''


def yard_order():
    rules=[f'offers1 g{i}' for i in range(11)]
    for i in [1,6]:
        rules[i]=f'offers2 g{i} 1 0 0 (by decide)'
    rules[3]='offers3 g3 1 0 (by decide)'
    rules[8]='offers3 g8 0 1 (by decide)'
    order_rules('Yard', PORTS, rules)


def main(write=False):
    stand('Yard',22,BOARD,pins)
    border()
    press('Yard',PORTS)
    yard_order()
    base = HERE.parent/'formal' if HERE.name == 'code' else HERE/'formal'
    for name, text in OUTPUT.items():
        text = text.replace('by code/lean_radial.py', 'by radial/lean_yard.py')
        text = text.replace('by radial/lean_radial.py', 'by radial/lean_yard.py')
        text = text.replace('private theorem traceRows_complete', 'theorem traceRows_complete')
        p = base/(name+'.lean')
        if write and (not p.is_file() or p.read_text('utf8') != text):
            p.write_text(text, encoding='utf8', newline='\n')
        assert p.read_text('utf8') == text, name
    print('Checked', len(OUTPUT), 'modules for simultaneous outlets.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
