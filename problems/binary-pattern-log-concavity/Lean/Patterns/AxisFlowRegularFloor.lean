import Patterns.AxisFlowRegularGap
import Patterns.AxisFlowSingle

/-!
# Contact bounds from the sharp pair threshold

This estimate uses the actual excess length and actual
central score. The two global cutoffs do not enter until
the last comparison with the first reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {c : Center} {z : ℝ}

theorem regular_gap (hp : 3 ≤ c.p) (hz : 0 ≤ z) (h : RegularPairs c.p z)
    (hi : 0 < c.row z c.k) :
    -(4*((c.k:ℝ)+1)*z) ≤ (c.k:ℝ)^2*factor c.p*c.gap z := by
  have hh : -(4*z*c.row z c.k^2) ≤ (c.k:ℝ)^2*factor c.p*
      (c.row z c.k^2-c.row z (c.k-1)*c.row z (c.k+1)) :=
    regular_words (c.atWeight z hz) hp h c.hk c.hn
  have he : c.gap z*c.row z c.k^2 = ((c.k:ℝ)+1)*
      (c.row z c.k^2-c.row z (c.k-1)*c.row z (c.k+1)) := by
    rw [Center.gap,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [mul_assoc _ (c.gap z),he]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (c.k:ℝ)+1 by positivity)]

theorem regular_floor (hp : 4 ≤ c.p) (hk : 4 ≤ c.k) (hz : 0 ≤ z)
    (ht : 8*((c.p:ℝ)-3)*z ≤ (c.p:ℝ)*(c.p-1)) (hi : 0 < c.row z c.k) :
    -(z/8) ≤ c.gap z := by
  have hh := regular_gap (by omega : 3 ≤ c.p) hz ((regular_iff hp hz).mpr ht) hi
  have hp' : (4:ℝ) ≤ c.p := by exact_mod_cast hp
  have hk' : (4:ℝ) ≤ c.k := by exact_mod_cast hk
  have hf : 10 ≤ factor c.p := by unfold factor; linarith
  have hu : 32*((c.k:ℝ)+1) ≤ (c.k:ℝ)^2*factor c.p := by
    have hv := mul_le_mul_of_nonneg_left hf (sq_nonneg (c.k:ℝ))
    nlinarith [sq_nonneg ((c.k:ℝ)-4)]
  apply le_of_mul_le_mul_left _ (show 0 < (c.k:ℝ)^2*factor c.p by linarith)
  linarith only [hh,mul_le_mul_of_nonneg_right hu hz]

theorem long_first (hp : 4 ≤ c.p) (hk : 4 ≤ c.k) (hz : 1 < z)
    (ht : 8*((c.p:ℝ)-3)*z ≤ (c.p:ℝ)*(c.p-1)) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z := by
  apply lt_of_lt_of_le _ (regular_floor hp hk (zero_le_one.trans hz.le) ht hi)
  rw [reference_one le_rfl (zero_le_one.trans hz.le)]
  norm_num [scale,Ray.rate]
  linarith

end Patterns.Weighted.AxisFlow
