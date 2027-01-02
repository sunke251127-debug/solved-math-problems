import Patterns.AxisPressureBox
import Patterns.AxisPressureScaled

/-!
# A one-corner test for the entire density box

For a target between zero and one the constant, linear and
quadratic comparison can be handled separately. The linear
and quadratic coefficients of the difference are negative.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

variable {a A b d q r : ℝ}

def lowerVar (a d : ℝ) := 15/8*a*(a-d) - 1/100000 + 105/512*(1/2-a)^2

def upperSquare (a : ℝ) := (15/8*a + 1/16)^2

theorem var_estimate (ha : 0 ≤ a) (hu : a ≤ 1/2)
    (hd : d ≤ b) (hq : 0 ≤ q) (hl : q ≤ 1/100000) :
    lowerVar a b ≤ scaledVar a d q := by
  have hb : q*(1+q) ≤ 1/100000*(1+1/100000) :=
    mul_le_mul hl (by linarith) (by positivity) (by norm_num)
  have ht : (1/2-a)^2 ≤ (1/2-a+q)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  unfold scaledVar lowerVar
  linarith only [mul_le_mul_of_nonneg_left hd ha,hb,ht]

theorem box_test (ha : 0 ≤ a) (hu : a ≤ A) (hA : A ≤ 1/2)
    (hb : 0 ≤ b) (hd : d ≤ b) (hq : 0 ≤ q) (hl : q ≤ 1/100000)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : upperSquare A < r*lowerVar A b) :
    scaledMean a q ^ 2 < r * scaledVar a d q := by
  have hm : scaledMean a q ^ 2 ≤ upperSquare a := by
    unfold scaledMean upperSquare
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hv := var_estimate ha (hu.trans hA) hd hq hl
  apply hm.trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hv hr)
  have hs := pow_le_pow_left₀ ha hu 2
  have hw := mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hs)
  have hu' := mul_le_mul_of_nonneg_left hu hr
  have ht := mul_le_mul_of_nonneg_right hu' hb
  unfold upperSquare lowerVar at he ⊢
  linarith only [he,hs,hw,hu,hu',ht]

end Patterns.Weighted.AxisPressure
