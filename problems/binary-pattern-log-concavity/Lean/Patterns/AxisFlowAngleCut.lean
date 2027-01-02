import Patterns.AxisFlowAngleSuppression

/-!
# Geometric decay on the whole semicircle

For small normalized angles the denominator can
be estimated at a fixed fraction of its quadratic
term. Larger angles will only improve the bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_pi (ht : |t| ≤ π) : t^2 ≤ 10 := by
  have hh := pow_le_pow_left₀ (abs_nonneg t) (ht.trans Real.pi_lt_d2.le) 2
  rw [sq_abs] at hh
  linarith only [hh]

theorem angle_cos (ht : |t| ≤ π) : t^2/5 ≤ 1-Real.cos t := by
  have hp : π^2 ≤ 10 := angle_pi (by rw [abs_of_pos Real.pi_pos])
  have hh : 1/5 ≤ 2/π^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [hp])
  linarith only [Real.cos_le_one_sub_mul_cos_sq ht,
    mul_le_mul_of_nonneg_right hh (sq_nonneg t)]

theorem angle_geo_eq (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    waveCut x t^2*(1+2*phaseVar x*(1-Real.cos t))=1 := by
  have hd : 0 < ‖1-arcPoint x t‖ :=
    (sub_pos.mpr hu).trans_le (wave_dist (arc_norm hx.le t))
  have he : (1-x)^2*(1+2*phaseVar x*(1-Real.cos t))=‖1-arcPoint x t‖^2 := by
    have hh := sub_pos.mpr hu
    rw [wave_dist_sq hx]
    unfold phaseVar Density.geom
    field_simp <;> ring
  rw [waveCut,waveDecay,div_pow,div_mul_eq_mul_div,he,div_self (by positivity)]

theorem angle_geo (hx : 0 < x) (hu : x < 1) (ht : |t| ≤ π)
    (hv : 0 ≤ v) (hl : v ≤ 1/10) (hh : v ≤ phaseVar x*t^2) :
    waveCut x t ≤ 1-9/50*v := by
  have hg := Density.geom_pos hx hu
  have hw : 0 ≤ phaseVar x := by unfold phaseVar; positivity
  have hc : 1+2/5*v ≤ 1+2*phaseVar x*(1-Real.cos t) := by
    linarith only [hh,mul_le_mul_of_nonneg_left (angle_cos ht) hw]
  have ha : waveCut x t^2*(1+2/5*v) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans (angle_geo_eq hx hu t).le
  apply le_of_sq_le_sq _ (by linarith only [hl])
  apply le_of_mul_le_mul_right (ha.trans _) (show 0 < 1+2/5*v by positivity)
  linarith only [mul_le_mul_of_nonneg_right hl hv,hv,pow_nonneg hv 3]

end Patterns.Weighted.AxisFlow
