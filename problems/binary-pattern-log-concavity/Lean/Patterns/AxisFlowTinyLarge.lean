import Patterns.AxisFlowTinyShift

/-!
# Third moments for widths from four to fifty-four

The extra factor p is needed for the cubic contribution.
At width four the power of x is exactly two. Higher
widths give at least one more factor of x.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_large_factor (hp : 4 ≤ p) (hw : p ≤ 54)
    (hx : 0 < x) (hu : x ≤ 1/1000000000) :
    (p:ℝ)*x^(p-2)*((p:ℝ)/2)^2 ≤ 16*x^2 := by
  by_cases hl : p=4
  · subst p
    norm_num <;> linarith
  have h₁ := pow_le_pow_of_le_one hx.le (by linarith only [hu] : x ≤ 1)
    (show 3 ≤ p-2 by omega)
  have h₂ : (p:ℝ) ≤ 54 := by exact_mod_cast hw
  have h₃ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (p:ℝ)/2)
    (by linarith only [h₂] : (p:ℝ)/2 ≤ 27) 2
  have h₄ := mul_le_mul h₂ h₁ (by positivity) (by norm_num)
  linarith only [mul_le_mul h₄ h₃ (sq_nonneg _) (by positivity),sq_nonneg x,
    mul_le_mul_of_nonneg_right hu (sq_nonneg x)]

theorem tiny_large (hp : 4 ≤ p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 0 < z) (ht : z ≤ 1187800) : (p:ℝ)*angleExtra p x (Density.share p x z) ≤ phaseVar x/5 := by
  have h₀ : 0 < p := by omega
  have hh : x < 1 := by linarith only [hu]
  obtain ⟨hg,_,hm⟩ := angle_geo_range hx (show x ≤ 1/1000 by linarith only [hu])
  have ha := Density.mean_nonneg h₀ hx hh
  have hb := (Density.mean_le_geom h₀ hx hh).trans hm
  have hc : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hl : saddleLoss p x^2 ≤ ((p:ℝ)/2)^2 := by
    unfold saddleLoss Density.cost
    exact pow_le_pow_left₀ (by linarith only [hc,hb]) (by linarith only [ha]) 2
  obtain ⟨he,hf⟩ := Density.share_bounds h₀ hx hh hz
  have hd := power_share (show 2 ≤ p by omega) hx hh hz
  have hy : Density.share p x z*(1-Density.share p x z^2) ≤ 8*1187800*x^(p-2) := by
    have hq : Density.share p x z*(1-Density.share p x z^2) ≤ 1-Density.share p x z^2 :=
      mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ he.le hf.le)) hf.le
    linarith only [hq,hd,sq_nonneg (1-Density.share p x z),
      mul_le_mul_of_nonneg_right ht (pow_nonneg hx.le (p-2))]
  rw [angleExtra]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hy hl (sq_nonneg _) (by positivity))
    (Nat.cast_nonneg p)).trans
  linarith only [tiny_large_factor hp hw hx hu,mul_le_mul_of_nonneg_right hu hx.le,hg,hx]

end Patterns.Weighted.AxisFlow
