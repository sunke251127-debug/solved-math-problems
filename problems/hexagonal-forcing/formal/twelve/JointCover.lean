import JointFamily

/-! The minimum number of orders for a complete collection. Four suffice exactly for one family of progressions. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Ternary
open World PointGroup
variable {D : World} {v n q : ℕ} {s : Bool}

variable {S : Finset ℕ} {x y z : ℕ}

theorem minimum_orders (h : PositiveOrders S) (v : collected S=catalogue) : 4≤S.card := by
  have u := collect_bound h
  rw [v,catalogue_size] at u
  omega

theorem covers_four (h : PositiveOrders S) (u : S.card=4) : collected S=catalogue ↔
    ∃ x y z, First x ∧ Second y ∧ Third z ∧ S={1,x,y,z} := by
  constructor
  · intro v
    obtain ⟨x,y,z,a,b,c,_,_,l⟩ := (best_choices h).mp (by rw [v,catalogue_size,u])
    exact ⟨x,y,z,a,b,c,eq_of_subset_of_card_le l (by rw [u];exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three _))⟩
  rintro ⟨x,y,z,a,b,c,rfl⟩
  have t := (best_choices h).mpr ⟨x,y,z,a,b,c,by simp,by simp,Subset.rfl⟩
  exact eq_of_subset_of_card_le (all_collected h) (by rw [t,u,catalogue_size])

theorem covers_progressions (a : First x) (b : Second y) (c : Third z) :
    ({1,x,y,z} : Finset ℕ).card=4 ∧ collected {1,x,y,z}=catalogue := by
  have p : PositiveOrders {1,x,y,z} := by
    intro j hj
    unfold First at a
    unfold Second at b
    unfold Third at c
    simp only [mem_insert,mem_singleton] at hj
    omega
  have v : ({1,x,y,z} : Finset ℕ).card=4 := by
    apply card_eq_four.mpr
    unfold First at a
    unfold Second at b
    unfold Third at c
    exact ⟨1,x,y,z,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩
  exact ⟨v,(covers_four p v).mpr ⟨x,y,z,a,b,c,rfl⟩⟩

theorem smallest_four : collected {1,9,18,30}=catalogue :=
  (covers_progressions (x:=9) (y:=18) (z:=30)
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ⟨by decide,by decide⟩).2

theorem economical_peak (h : PositiveOrders S) (u : S.card=4) (p : collected S=catalogue) :
    ∃ z ∈ S, 30≤z := by
  obtain ⟨x,y,z,_,_,c,rfl⟩ := (covers_four h u).mp p
  exact ⟨z,by simp,c.1⟩

end Ternary

end Hex.Honey
