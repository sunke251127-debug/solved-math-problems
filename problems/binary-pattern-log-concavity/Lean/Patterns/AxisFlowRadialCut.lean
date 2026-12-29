import Patterns.AxisFlowRadialExponential

/-!
# Controlling the truncated geometric term by the free variance

One site stays outside the exponential estimate. Its factor
x cancels exactly with the x in the free variance.
The bound therefore also works as x tends to zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem radial_reciprocal (hp : 0 < p) (hu : x < 1) :
    width p x*((p:ℝ)*(1-x)) = 1 := by
  have ht := sub_pos.mpr hu
  unfold width Density.geom
  field_simp <;> ring

theorem radial_free_eq (hp : 0 < p) (hu : x < 1) :
    radialFree (width p x) (1/(p:ℝ)) = x*width p x^2 := by
  have ht := sub_pos.mpr hu
  unfold radialFree width Density.geom
  field_simp <;> ring

theorem radial_power_cut (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1)
    (ha : width p x < 9/100) :
    324*x^p ≤ radialFree (width p x) (1/(p:ℝ)) := by
  have hn : 0 < p := by omega
  have ht : 0 < (p:ℝ)*(1-x) := mul_pos (by positivity) (sub_pos.mpr hu)
  have he := radial_reciprocal hn hu
  have hy : 100/9 ≤ (p:ℝ)*(1-x) := by
    linarith only [he,mul_lt_mul_of_pos_right ha ht]
  rw [radial_free_eq hn hu]
  have hh := mul_le_mul_of_nonneg_right (radial_power hp hx hu hy) (sq_nonneg (width p x))
  have hw := congrArg (fun u : ℝ => 324*x^p*u^2) he
  linarith only [hh,hw]

theorem radial_tail (hx : 0 < x) (h : 324*x ≤ v) (hv : v ≤ 1) :
    320*Density.geom x ≤ v := by
  have hu : 0 < 1-x := by linarith only [h,hv]
  rw [Density.geom,← mul_div_assoc,div_le_iff₀ hu]
  linarith only [h,hx,mul_le_of_le_one_left hx.le hv]

end Patterns.Weighted.AxisFlow
