import DeltaFan
import DeltaSeat
import DeltaStrip
import DeltaShow

/-! The two trivalent signatures are controlled by one common positive region. In the two-port case its entire mass is accounted for by the two components and five central cells. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World
open Grow Books.Sections Shores
variable (D : World) {i j : D.Area} {t u : D.Gate} {k : ℕ}
open Shores.Delta
variable {r : D.Area} {s : D.Gate}

theorem fork_strip (hk : 3≤k) (a : Optimal D.A k) (y : D.A.card%35=14)
    (f : D.fee r=3) (v : t ∈ D.forks 3)
    (h : r ∈ D.adjacentAreas t) {z : ℕ}
    (j : D.valence r t=1-(z:ℤ)) (g : z=1 ∨ z=0) :
    Strip D.A.card (22*z) (D.breadth t r) (D.widths t) := by
  have u := D.center_mark hk a f h
  have w := D.widths_triple hk a v
  obtain ⟨x,l,e,b,c⟩ := D.fork_form hk a f v h
  rw [e] at w ⊢
  exact strip_of_residues w y (by omega) g b c

def Duo (h q : ℕ) (X Y : Multiset ℕ) :=
  ∃ x y : ℕ, (q=2 ∧ x+y+5=h ∧ Strip h 22 x X ∧ Strip h 22 y Y) ∨
    (q=4 ∧ x+y+14≤h ∧ Strip h 0 x X ∧ Strip h 0 y Y)

theorem duo_rule (hk : 3≤k) (a : Optimal D.A k) (p : 0<(D.figures r).D)
    (f : t ∈ D.forks 3) (g : s ∈ D.forks 3) (n : t≠s) :
    D.A.card%35=14 ∧ Duo D.A.card (D.figures r).q (D.widths t) (D.widths s) := by
  have l : 2≤(D.forks 3).card := one_lt_card.mpr ⟨t,f,s,g,n⟩
  obtain ⟨u,b,_,_,d,w,_,_,q⟩ := D.double_profile trine_tables hk a p l
  have h : D.A.card%35=14 := by
    have := a.2.2.2.trans (main_result.2.2 _ hk).1
    omega
  have c := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p f)).1
  have e := D.at_area.mpr (D.at_joint.mp (D.root_near hk a p g)).1
  have v := D.core_mass hk a d
  have m := D.breadth_pair hk a c e n
  refine ⟨h,D.breadth t r,D.breadth s r,?_⟩
  rcases q with q | ⟨_,q⟩
  · have z := q.1
    have j := m.2 z
    refine .inl ⟨z,by omega,?_,?_⟩
    · exact D.fork_strip hk a h w f c (z:=1) (q.2.2 _ f).2 (.inl rfl)
    exact D.fork_strip hk a h w g e (z:=1) (q.2.2 _ g).2 (.inl rfl)
  have z := q.1
  refine .inr ⟨z,by omega,?_,?_⟩
  · exact D.fork_strip hk a h w f c (z:=0) (by have := (q.2.2 _ f).2;omega) (.inr rfl)
  exact D.fork_strip hk a h w g e (z:=0) (by have := (q.2.2 _ g).2;omega) (.inr rfl)

end World
end Hex.Honey
