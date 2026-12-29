import TrineRaysExact
import TernaryDetail

/-! Simultaneous classification of positive ternary multiplicity, number of negative incidences, central valency and full stabilizer up to grid conjugacy. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {r : ℕ} {b e : Bool}

theorem signed_iff (hk : 1≤k) (x : 0<v) :
    (∃ A, Optimal A k ∧ ShowsMode A v n q ∧ Detail A r b s) ↔ Signed k v n q r b s := by
  refine ⟨fun ⟨_,a,t,d⟩ => signed_must hk a x t d,?_⟩
  rintro (⟨rfl,rfl,rfl,j⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,rfl,h⟩)
  · obtain ⟨_,a,t,y⟩ := (rigid_modes hk x).mpr j
    exact ⟨_,a,t,unsigned ((asymmetric_iff (card_pos.mpr a.1.1)).mpr y)⟩
  · obtain ⟨_,a,t,w⟩ := (motion_iff hk x).mpr h
    exact ⟨_,a,t,detail_single.mpr (trine_single hk a (shape_triple t x) w)⟩
  obtain ⟨_,a,t,w⟩ := (motion_iff hk x).mpr h
  have l := shape_triple t x
  have z := lower hk a l
  exact ⟨_,a,t,unsigned ((half_only_iff (by omega) a).mpr (trine_half hk a l w.2))⟩

theorem grid_iff (hk : 1≤k) (x : 0<v) :
    (∃ A, Optimal A k ∧ ShowsMode A v n q ∧ GridType A r b s e) ↔
      Marked k v n q r b s e := by
  unfold Marked
  rw [← signed_iff hk x]
  constructor
  · rintro ⟨A,a,t,d⟩
    exact ⟨⟨_,a,t,d.1⟩,(grid_orders hk a d.1).mp d⟩
  rintro ⟨⟨_,a,t,d⟩,u⟩
  exact ⟨_,a,t,(grid_orders hk a d).mpr u⟩

end Ternary

end Hex.Honey
