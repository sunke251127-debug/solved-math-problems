import Patterns.AxisPressureCutoff

/-!
# Scaled mean and variance at a fixed share

The variables a, d and q correspond to the scaled untruncated
mean, reciprocal length and truncation correction. The numerator
is increasing in a. The variance admits a quadratic lower bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density

variable {p : ℕ}

def scaledMean (a q : ℝ) := 15/8*a + 1/16 - 7/8*q

def scaledVar (a d q : ℝ) := 15/8*a*(a-d) - 7/8*q*(1+q) + 105/512*(1/2-a+q)^2

theorem scale_mean (hp : 0 < p) (x : ℝ) :
    Density.slope p x (7/8) = p * scaledMean (width p x) (geom (x^p)) := by
  have ht : 0 < (p:ℝ) := by positivity
  unfold Density.slope cost mean scaledMean width
  field_simp
  <;> ring

theorem scale_spread (hp : 0 < p) (x : ℝ) :
    spread p x (7/8) = (p:ℝ)^2 * scaledVar (width p x) (1/p) (geom (x^p)) := by
  have ht : 0 < (p:ℝ) := by positivity
  unfold spread variance cost mean scaledVar width
  field_simp
  <;> ring

theorem scaled_comparison {a d q : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/40)
    (hd : d ≤ 1/55) (hq : 0 ≤ q) (hl : q ≤ 1/10000) :
    scaledMean a q ^ 2 < 23/25 * scaledVar a d q := by
  have hn : scaledMean a q ^ 2 ≤ (15/8*a + 1/16)^2 := by
    unfold scaledMean
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hv : 15/8*a*(a-1/55) - 101/1000000 + 105/512*(1/2-a)^2 ≤ scaledVar a d q := by
    have hb : q*(1+q) ≤ 1/10000*(1+1/10000) :=
      mul_le_mul hl (by linarith) (by positivity) (by norm_num)
    have ht : (1/2-a)^2 ≤ (1/2-a+q)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    unfold scaledVar
    linarith only [mul_le_mul_of_nonneg_left hd ha,hb,ht]
  linarith only [hn,hv,hu,mul_nonneg ha (sub_nonneg.mpr hu)]

end Patterns.Weighted.AxisPressure
