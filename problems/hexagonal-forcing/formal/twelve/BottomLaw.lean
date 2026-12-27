import JointWings
import BottomSample

/-! One count suffices for every positive order. For k at least seven
we give a decoder and characterize both extremal readings. -/
namespace Hex.Honey
open Finset Grow Charge Radial
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
variable {A B : Finset Pt} {k : ℕ} {W : List ℕ}

theorem joint_bottom (h : 1≤k) (a : JointOptimal A k) (b : JointOptimal B k) :
    frequency A k=frequency B k ↔ frequency A=frequency B :=
  across_bottom word_law T_six h a b

theorem joint_bottom_count (h : 1≤k) : (bottoms k).ncard=T k :=
  bottoms_size word_law T_six h

theorem joint_bottom_small :
    bottoms 1={2} ∧ bottoms 2={8} ∧ bottoms 3={24} ∧
    bottoms 4={30,64} ∧ bottoms 5={62} ∧ bottoms 6={126} := by
  have j : J 5=256 := by rw [J_all (by decide)];decide +kernel
  have v : J 6=512 := by rw [J_all (by decide)];decide +kernel
  exact ⟨bottom_one,bottom_two,bottom_three,bottom_four,bottom_five j,bottom_six v T_six⟩

theorem joint_bottom_decode (D : World) (h : 7≤k) (a : JointOptimal D.A k) :
    W ∈ guess k (frequency D.A k) ↔ D.Reading ((k-3)/4) W :=
  (word_law k h).decode_one D a

theorem joint_bottom_valid (h : 7≤k) (z : ℕ) :
    (guess k z).Nonempty ↔ z ∈ bottoms k :=
  (word_law k h).guess_valid z

theorem joint_bottom_exact (h : 7≤k) (a : JointOptimal A k) :
    ∃ W, guess k (frequency A k)={W,W.reverse} :=
  (word_law k h).guess_exact a

theorem joint_bottom_ends (h : 7≤k) :
    IsLeast (bottoms k) (series (0:ℕ) (Low.central ((k-3)/4) ((k-3)%4))) ∧
    IsGreatest (bottoms k) (series (0:ℕ) (Low.peak ((k-3)/4) ((k-3)%4))) :=
  (word_law k h).bottom_ends (by omega)

theorem joint_bottom_central (D : World) (h : 7≤k) (a : JointOptimal D.A k) :
    IsLeast (bottoms k) (frequency D.A k) ↔
      D.Reading ((k-3)/4) (Low.central ((k-3)/4) ((k-3)%4)) :=
  (word_law k h).bottom_central (by omega) D a

theorem joint_bottom_peak (D : World) (h : 7≤k) (a : JointOptimal D.A k) :
    IsGreatest (bottoms k) (frequency D.A k) ↔
      D.Reading ((k-3)/4) (Low.peak ((k-3)/4) ((k-3)%4)) :=
  (word_law k h).bottom_peak (by omega) D a

end Hex.Honey
