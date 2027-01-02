import Patterns.AxisFlowHighWalkMean

/-!
# Consecutive means with a boundary

The first step can include a boundary of zero
delay. The second branch on later steps skips
a slot and consumes the full width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.decline_start (H : HighRange p n r s) (m : Model Z) :
    decline m p n 0 s = conditional m p n 0 s*walkDrop m p n 0 s := by
  have hh := mixed_mean (H.walk_pos m (Nat.zero_le _))
    (H.pos m (Nat.zero_le _) (Nat.zero_le _))
    (H.pos m H.r_pos (Nat.zero_le _))
    (expand_one m p n 0 s) (expand_one m p n 0 (s+1))
  rw [decline,hh,conditional,walkDrop]
  ring

theorem HighRange.decline_step (H : HighRange p n r s) (m : Model Z) (hi : i+1 ≤ r) :
    decline m p n (i+1) s =
      conditional m p n (i+1) s*walkDrop m p n (i+1) s +
        (1-conditional m p n (i+1) s)*(fullShift m p n i s-decline m p n i s) := by
  have he : ∀ j, tier m p n (i+2) 0 j = walk m p n (i+1) 0 j+m.z*tier m p n i p j := by
    intro j
    rw [expand_two,zero_add]
  have hh := mixed_mean (H.walk_pos m hi)
    (H.pos m (by omega : i ≤ r) le_rfl)
    (H.row_pos m (high_origin p (Nat.succ_le_succ hi)) (Nat.le_succ s))
    (he s) (he (s+1))
  rw [decline,hh,conditional,walkDrop,fullShift,decline]
  ring

theorem high_initial (hp : 18 ≤ W) (ht : 0 ≤ t) (hq : 0 ≤ q) (hu : q ≤ 1)
    (ha : |q-A| ≤ 6*t*q) (hw : (W+1)/2-2*W*t ≤ U ∧ U ≤ (W+1)/2) :
    |q*U-A*((W+1)/2)| ≤ 6*W*t := by
  have hh := mul_le_mul_of_nonneg_right hp (mul_nonneg ht hq)
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ W*t by
    exact mul_nonneg (by linarith only [hp]) ht)
  have h := mul_nonneg ht hq
  have hb : 0 ≤ W+1 := by linarith only [hp]
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hb,
      mul_le_mul_of_nonneg_left hw.1 hq,hh,hv,h]
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hb,
    mul_le_mul_of_nonneg_left hw.2 hq,hh,hv,h]

end Patterns.Weighted.AxisFlow
