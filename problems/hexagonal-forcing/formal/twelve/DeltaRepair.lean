import DeltaShards

/-! The surviving central reading determines which local core occurred. A five-cell core uniquely determines the lost pair. The fourteen-cell case has a finite interval of possibilities. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Delta
variable {h m n a b c d : ℕ} {X Y U V : Multiset ℕ} {A : Finset Pt}
variable {M N Z : Multiset ℕ} {q q' : ℕ}

def Fixed (Z : Multiset ℕ) (q : ℕ) :=
  (q=2 ∧ ∃ x ∈ Z, x%35=22) ∨ (q=4 ∧ ∀ x ∈ Z, x%35≠22)

theorem Fixed.unique (p : Fixed Z q) (r : Fixed Z q') : q=q' := by
  rcases p with ⟨e,x,i,w⟩|⟨e,f⟩ <;> rcases r with ⟨g,y,j,k⟩|⟨g,t⟩
  · exact e.trans g.symm
  · exact False.elim (t x i w)
  · exact False.elim (f y j k)
  exact e.trans g.symm

def Options (h q a b : ℕ) :=
  (q=2 ∧ 57≤a ∧ a%35=22 ∧ a+b+5=h) ∨
  (q=4 ∧ 70≤a ∧ a%35=0 ∧ a+b+14≤h)

def Repair (h q : ℕ) (M Z : Multiset ℕ) :=
  ∃ a b, Options h q a b ∧ Remnant h (if q=2 then 22 else 0) M Z a b

theorem Repair.fixed (p : Repair h q M Z) : Fixed Z q := by
  obtain ⟨a,b,v,w⟩ := p
  have f := w.mark
  rcases v with ⟨e,_⟩|⟨e,_⟩
  · exact .inl ⟨e,b,w.live,by rw [if_pos e] at f; exact f⟩
  refine .inr ⟨e,fun x l m => ?_⟩
  have := w.single x l (.inl m)
  rw [if_neg (by omega : q≠2)] at f
  omega

theorem Repair.unique (p : Repair h q M Z) (r : Repair h q' N Z)
    (w : q=2 ∨ h<259) : M=N := by
  have e := p.fixed.unique r.fixed
  subst q'
  obtain ⟨a,b,i,g⟩ := p
  obtain ⟨c,d,j,l⟩ := r
  have s : d=b := g.single d l.live (by have := l.mark;unfold Central;split at this <;> omega)
  subst d
  have n : a=c := by
    have := g.lt
    have := l.lt
    have v := g.mark
    unfold Options at i j
    split at v <;> omega
  rw [g.restore,l.restore,n]

end Shores.Delta
end Hex.Honey
