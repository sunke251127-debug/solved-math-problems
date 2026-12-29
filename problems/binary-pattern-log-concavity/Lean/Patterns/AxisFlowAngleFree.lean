import Patterns.AxisFlowAngleOdd

/-!
# Comparing free spread and full spread

For radii at most one thousandth the geometric
attenuation stays above 19/20 even at the end of
the semicircle. This preserves the dimer correction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_geo_range (hx : 0 < x) (hu : x ≤ 1/1000) :
    x ≤ phaseVar x ∧ phaseVar x ≤ 2*x ∧ Density.geom x ≤ 1/100 := by
  have hh : x < 1 := by linarith only [hu]
  have hg := Density.geom_pos hx hh
  have hl : x ≤ Density.geom x := by
    rw [Density.geom,le_div_iff₀ (sub_pos.mpr hh)]
    linarith only [sq_nonneg x]
  have hm : Density.geom x ≤ 3/2*x := by
    rw [Density.geom,div_le_iff₀ (sub_pos.mpr hh)]
    linarith only [mul_le_mul_of_nonneg_right hu hx.le,hx]
  have ht : Density.geom x ≤ 1/100 := by linarith only [hm,hu]
  unfold phaseVar
  exact ⟨by linarith only [hl,sq_nonneg (Density.geom x)],
    by linarith only [hm,hx,mul_le_mul_of_nonneg_left ht hg.le],ht⟩

theorem angle_free (hx : 0 < x) (hu : x ≤ 1/1000) (ht : |t| ≤ π) :
    19/20 ≤ waveCut x t ∧ waveCut x t ≤ 1-9/50*(phaseVar x*t^2) := by
  have hh : x < 1 := by linarith only [hu]
  obtain ⟨hl,hm,_⟩ := angle_geo_range hx hu
  have hg := hx.trans_le hl
  constructor
  · have hd := (sub_pos.mpr hh).trans_le (wave_dist (arc_norm hx.le t))
    rw [waveCut,waveDecay,le_div_iff₀ hd]
    have ha := norm_sub_le (1:ℂ) (arcPoint x t)
    rw [norm_one,arc_norm hx.le] at ha
    linarith only [ha,hu]
  apply angle_geo hx hh ht (by positivity) _ le_rfl
  linarith only [mul_le_mul hm (angle_pi ht) (sq_nonneg _) (by positivity),hu]

theorem angle_spread (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    Density.spread p x (Density.share p x z) ≤
      2*phaseVar x+angleExtra p x (Density.share p x z) := by
  rw [saddle_spread,angleExtra,phaseVar]
  linarith only [fixed_spread_upper hp hx hu hz]

end Patterns.Weighted.AxisFlow
