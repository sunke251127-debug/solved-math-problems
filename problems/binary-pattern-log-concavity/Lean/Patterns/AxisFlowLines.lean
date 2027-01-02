import Patterns.SlopeReference
import Patterns.AxisFamilies

/-!
# Comparison of an affine gap to both reference branches

Before the displacement bound, the comparison is with one.
After that bound use the upper line for the odd branch.
A single pair of coefficient estimates suffices everywhere.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K p k b : ℕ} {g s z : ℝ}

theorem above (hp : 1 ≤ P) (K : ℕ) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (hr : s ≤ Ray.rate P (firstOddAtLeast K))
    (hw : 1+s*Slope.width P (firstOddAtLeast K) < g) :
    reference P K z < g-s*z := by
  let j := firstOddAtLeast K
  rcases le_or_gt z (Slope.width P j) with he|he
  · have hh : reference P K z < 1 := by
      simpa using reference_lt P K 0 z
    linarith only [hh,hw,mul_le_mul_of_nonneg_left he hs]
  have hu : scale 1 j < 1 := by
    unfold scale
    exact (div_lt_one (by positivity)).mpr (by linarith)
  apply lt_of_le_of_lt (Slope.upper hp K hz)
  linarith only [hu,hw,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr he.le)]

theorem price (hp : 1 ≤ P) (hl : P ≤ p) (hj : firstOddAtLeast K ≤ k+1)
    (hs : 0 ≤ s) (h : s*(((k:ℝ)+3)*(p:ℝ)^2) < 4) :
    s ≤ Ray.rate P (firstOddAtLeast K) := by
  have hc : 0 < (P:ℝ) := by exact_mod_cast hp
  have hb : (firstOddAtLeast K:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hj
  rw [Ray.rate,le_div_iff₀ (by positivity)]
  apply le_trans _ h.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith)
    (by gcongr) (by positivity) (by positivity)) hs

theorem allowance_width (hl : P ≤ p) (hj : firstOddAtLeast K ≤ k+1) :
    Slope.width P (firstOddAtLeast K) ≤
      (p:ℝ)^2*((k:ℝ)*((k:ℝ)+4)/12) := by
  have hb : (firstOddAtLeast K:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hj
  rw [Slope.width_eq (firstOddAtLeast_odd K)]
  calc
    _ ≤ (P:ℝ)^2*((k:ℝ)*((k:ℝ)+4)/12) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by gcongr

theorem payment (hl : P ≤ p) (hj : firstOddAtLeast K ≤ k+1)
    (hs : 0 ≤ s) (h : s*(((k:ℝ)+3)*(p:ℝ)^2)*((b:ℝ)+3) < 48) :
    s*Slope.width P (firstOddAtLeast K) ≤
      4*(k:ℝ)*((k:ℝ)+4)/(((k:ℝ)+3)*((b:ℝ)+3)) := by
  apply (mul_le_mul_of_nonneg_left (allowance_width hl hj) hs).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.le
    (show 0 ≤ (k:ℝ)*((k:ℝ)+4) by positivity)]

end Patterns.Weighted.AxisFlow
