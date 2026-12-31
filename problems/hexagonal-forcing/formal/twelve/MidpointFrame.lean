import StandardMotion
import CommonMove

/-! If the central pair is 0 and (1,0), every symmetry fixes its midpoint. Only turns 2 and 5 can give mirror symmetries about that point. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace PointGroup
variable {i j : I} {b : Bool}

variable {r : ℕ} {s e : Bool} {p q : Pt}

theorem anchored_sum (l : 0<A.card) (u : IsHalfTurn g) (w : A=A.image g.map)
    (x : g.map 0=(1,0)) (v : A=A.image h.map) : Anchored true h := by
  have y (p : Pt) : baryVector A (g.map p)= -baryVector A p := by
    have m := g.bary A p
    rw [← w] at m
    rw [m]
    change g.map (baryVector A p)-g.map 0=_
    rw [u.point,u.point]
    simp
  have t (p) : baryVector A (h.map p)=h.linearPart (baryVector A p) := by
    have m := h.bary A p
    rw [← v] at m
    exact m
  have z : h.map (1,0)=g.map (h.map 0) := by
    apply bary_injective l
    rw [y,← x,t,t,y,map_neg]
  change h.map 0+h.map (1,0)=(1,0)
  rw [z,u.point]
  rw [u.point,sub_zero] at x
  rw [x,add_sub_cancel]

theorem edge_direction (n : Anchored true g) (m : g.mirror=true) :
    g.turn=2 ∨ g.turn=5 := by
  have t : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide
  rcases t g.turn with h|h|h|h|h|h <;>
    simp [Anchored,Pose.map,m,h,Chart.rot,Prod.ext_iff] at n ⊢ <;> omega

theorem edge_model (u : Has A 2 b)
    (p : ∀ h : Pose, A=A.image h.map → Anchored true h) (s : Bool) (f : Pose) :
    A=A.image f.map ↔ Model 2 b s true f := by
  apply matches_model u p
  intro v
  subst b
  have w : angles A true=({2,5} : Finset I) := by
    apply eq_of_subset_of_card_le
    · intro j t
      obtain ⟨g,m,rfl,h⟩ := angle_iff.mp t
      rw [mem_insert,mem_singleton]
      exact edge_direction (p g h) m
    rw [(counts u).2]
    decide
  rw [w]
  change (5:I) ∈ ({2,5} : Finset I)
  decide

end PointGroup

end Hex.Honey
