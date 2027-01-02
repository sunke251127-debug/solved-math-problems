import Patterns.AxisFlowSaddleSmall

/-!
# Transferring the speed estimate to the actual length

The boundary offset is at most one. The number
of slots is at most k+1. Only the geometric part
of the speed can remain large at small radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density Set

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

theorem SaddleAt.length_le (h : SaddleAt c z x) :
    (c.n:ℝ) ≤ AxisPressure.speed c.p z x*((c.k:ℝ)+1) := by
  have hn : c.n ≤ usable c+1 := by
    unfold usable offset
    split <;> omega
  obtain ⟨_,hs,ht⟩ := slot_range c
  have hr : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    exact_mod_cast (by omega : slotsAt c ≤ c.k+1)
  have hm : 0 ≤ AxisPressure.speed c.p z x := by
    rw [h.2]
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hm)
  rw [h.balance]
  exact_mod_cast hn

theorem SaddleAt.small_length (h : SaddleAt c z x) (hp : 55 ≤ c.p) (hk : 278 ≤ c.k)
    (hz : 0 < z) (hl : z/(c.p:ℝ)^2 ≤ 85*((c.k:ℝ)+2)^2)
    (he : ((c.k:ℝ)+2)^10*x^c.p ≤ 1) :
    (c.n:ℝ)*(1-x) ≤ 2*(c.k:ℝ)+3 := by
  have hw : 280 ≤ (c.k:ℝ)+2 := by exact_mod_cast (by omega : 280 ≤ c.k+2)
  have ht := small_speed hp h.1.1 h.1.2 hz hw hl he
  have ha := mul_le_mul_of_nonneg_right h.length_le (sub_pos.mpr h.1.2).le
  rcases le_total (AxisPressure.speed c.p z x*(1-x)) 2 with hu|hu
  · linarith only [ha,mul_le_mul_of_nonneg_right hu (show 0 ≤ (c.k:ℝ)+1 by positivity)]
  linarith only [ha,hu,ht]

end Patterns.Weighted.AxisFlow
