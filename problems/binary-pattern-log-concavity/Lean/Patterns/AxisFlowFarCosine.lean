import Patterns.AxisFlowFarProfile

/-!
# A second-order bound for the geometric factor

Write g for the geometric variance times the
squared angle. Retain the coefficient one in
the linear term of the reciprocal.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_cosine (t : ℝ) : t^2-t^4/12 ≤ 2*(1-Real.cos t) := by
  have hh := (Complex.abs_re_le_norm _).trans (tiny_even t)
  rw [Complex.add_re,Complex.sub_re,Complex.add_re,broad_unit_re,broad_unit_re,
    Real.cos_neg,show (2:ℂ).re=(2:ℝ) by norm_num,Complex.ofReal_re] at hh
  linarith only [(abs_le.mp hh).2]

theorem far_reciprocal (ha : 0 ≤ a) (hu : a ≤ 1) (hg : 0 ≤ g)
    (hd : g ≤ d) (ht : a*(1+g-d*g/12) ≤ 1) :
    a ≤ 1-g+2*d*g := by
  have hp := mul_nonneg (hg.trans hd) hg
  by_cases hh : a ≤ 1-g
  · linarith only [hh,hp]
  linarith only [ht,mul_le_mul_of_nonneg_right hu hp,mul_le_mul_of_nonneg_right hd hg,hp,
    mul_le_mul_of_nonneg_right (not_le.mp hh).le hg]

theorem far_cut_quad (hx : 0 < x) (hu : x < 1) (hf : 1+Density.geom x ≤ 164) (t : ℝ) :
    waveCut x t^2 ≤ 1-phaseVar x*t^2+2*(164*t)^2*(phaseVar x*t^2) := by
  have hm := Density.geom_pos hx hu
  have hg : 0 ≤ phaseVar x := by unfold phaseVar; positivity
  have hb : phaseVar x ≤ 164^2 := by
    rw [phaseVar]
    linarith only [pow_le_pow_left₀ (by positivity) hf 2,hm]
  have ha := wave_decay hu (arc_norm hx.le t)
  apply far_reciprocal (sq_nonneg _) (pow_le_one₀ ha.1.le ha.2) (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg t)]
  apply le_trans _ (angle_geo_eq hx hu t).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (far_cosine t) hg,
    show 0 ≤ phaseVar x*t^4 by positivity]

end Patterns.Weighted.AxisFlow
