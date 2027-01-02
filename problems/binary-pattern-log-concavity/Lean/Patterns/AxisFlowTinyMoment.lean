import Patterns.AxisFlowTinyLength

/-!
# The single-tile cubic sum

The absolute third moment before division by
the monomer mass is at most 1.02 times x².
This estimate also covers width one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_cube (hp : 0 < p) (hw : p ≤ 54)
    (hx : 0 < x) (hu : x ≤ 1/1000000000) :
    (∑ j ∈ range p, |phaseLength p x j|^3*x^(j+1)) ≤
      102/100*(phaseVar x*Density.words p x) := by
  have hh : x < 1 := by linarith only [hu]
  have hg := (angle_geo_range hx (by linarith only [hu])).1
  have hm := monomer_floor hp hx hh
  have ha := sum_le_sum (s:=range p) fun j hj =>
    tiny_length hp hw hx hu (mem_range.mp hj)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ha
  have hb : (∑ j ∈ range p, if j=1 then x^2 else 0) ≤ x^2 := by
    by_cases h : 1 ∈ range p
    · rw [sum_eq_single_of_mem 1 h,if_pos rfl]
      intro j _ hj
      exact if_neg hj
    rw [sum_eq_zero]
    · exact sq_nonneg x
    intro j hj
    exact if_neg (fun he : j = 1 => h (he ▸ hj))
  have h₁ : (p:ℝ) ≤ 54 := by exact_mod_cast hw
  have h₂ := mul_le_mul hg hm hx.le (hx.le.trans hg)
  linarith only [ha,hb,h₂,sq_nonneg x,mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    mul_le_mul_of_nonneg_right h₁ (pow_nonneg hx.le 3)]

theorem tiny_tile (hp : 0 < p) (hw : p ≤ 54)
    (hx : 0 < x) (hu : x ≤ 1/1000000000) (ht : 0 ≤ t) :
    ‖phaseShort p x t-1+↑(t^2*Density.variance p x/2:ℝ)‖ ≤
      17/100*t*(t^2*phaseVar x) := by
  have hh : x < 1 := by linarith only [hu]
  have hm := Density.words_pos hp hx hh
  apply le_of_mul_le_mul_right _ hm
  rw [← Complex.norm_of_nonneg hm.le,← norm_mul,bell_tile_sum hp hx hh,Complex.norm_of_nonneg hm.le]
  apply (norm_sum_le _ _).trans
  have hl (j : ℕ) : ‖bellRem (phaseUnit (phaseLength p x j*t)) (phaseLength p x j*t)
      ((phaseLength p x j*t)^2)*(↑(x^(j+1)):ℂ)‖ ≤
      (t^3/6)*(|phaseLength p x j|^3*x^(j+1)) := by
    rw [norm_mul,Complex.norm_of_nonneg (pow_pos hx _).le]
    apply (mul_le_mul_of_nonneg_right (bell_unit _) (pow_pos hx (j+1)).le).trans
    rw [abs_mul,abs_of_nonneg ht,mul_pow]
    exact le_of_eq (by ring)
  apply (sum_le_sum (s:=range p) fun j _ => hl j).trans
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (tiny_cube hp hw hx hu)
    (show 0 ≤ t^3 by positivity)]

end Patterns.Weighted.AxisFlow
