import DeltaEqual
import DeltaRay14
import DeltaRay18

/-! Exact list of double trivalent signatures at order eighteen, counted up to interchanging the two gates. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {X Y : Multiset ℕ} {q : ℕ} {s : D.Gate}

def book18 : Finset (Multiset (Multiset ℕ)) :=
  {{{57,119,132},{92,84,132}},{{57,119,132},{92,97,119}},{{70,119,119},{70,119,119}}}

theorem book18_count : book18.card=3 := by decide +kernel

theorem short92 (v : Strip 154 22 92 X) :
    X={92,84,132} ∨ X={92,97,119} := by
  obtain ⟨x,y,_,_,_,_,_,rfl⟩ := v
  rcases (show x=22 ∨ x=57 by omega) with e|e
  · rw [e,show y=70 by omega]
    decide
  rw [e,show y=35 by omega]
  decide

theorem book18_tag (v : Duo 154 q X Y) :
    (q=2 ∧ ({X,Y} : Multiset (Multiset ℕ)) ∈ book18) ∨
      (q=4 ∧ X={70,119,119} ∧ Y={70,119,119}) := by
  obtain ⟨x,y,w⟩ := v
  rcases w with ⟨n,z,i,j⟩|⟨n,z,i,j⟩
  · refine .inl ⟨n,?_⟩
    have := i.min_two
    have := j.min_two
    rcases (show x=57 ∨ y=57 by omega) with e|e
    · rw [e] at i
      rw [show y=92 by omega] at j
      rcases short92 j with g|g <;> rw [g,i.first_two] <;> decide +kernel
    rw [e] at j
    rw [show x=92 by omega] at i
    rcases short92 i with g|g <;> rw [g,j.first_two] <;> decide +kernel
  have := i.min_four
  have := j.min_four
  rw [show x=70 by omega] at i
  rw [show y=70 by omega] at j
  exact .inr ⟨n,i.first_four,j.first_four⟩

theorem pair_sizes (e : t≠s) (p : D.forks 3={t,s}) :
    D.forkSizes={D.widths t,D.widths s} := by
  rw [forkSizes,p,insert_val_of_notMem (show t ∉ ({s} : Finset D.Gate) by simp [e]),
    singleton_val,Multiset.map_cons,Multiset.map_singleton]
  rfl

theorem eighteen_form (a : Optimal D.A 18) (c : (D.forks 3).card=2) (r : D.Area)
    (u : 0<(D.figures r).D) : D.forkSizes ∈ book18 ∧
      ((D.figures r).q=4 → D.forkSizes={{70,119,119},{70,119,119}}) := by
  obtain ⟨t,s,n,z⟩ := card_eq_two.mp c
  rw [D.pair_sizes n z]
  have w := (D.duo_rule (by decide) a u (by rw [z];simp) (by rw [z];simp) n).2
  rw [a.2.2.2,formula] at w
  rcases book18_tag w with ⟨b,h⟩|⟨_,x,y⟩
  · exact ⟨h,by omega⟩
  rw [x,y]
  exact ⟨by decide +kernel,fun _ => rfl⟩

end World
end Hex.Honey
