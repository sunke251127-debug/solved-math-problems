import Patterns.AxisFlowAngleEven

/-!
# Absorbing the remaining variance from width four onward

Use the bound on x before comparing powers. The
constant stays uniform through width fifty-four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_large (hp : 4 ≤ p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 0 < z) (ht : z ≤ 1187800) : angleExtra p x (Density.share p x z) ≤ phaseVar x/10 := by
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
  apply (mul_le_mul hy hl (sq_nonneg _) (by positivity)).trans
  linarith only [angle_large_factor hp hw hx hu,mul_le_mul_of_nonneg_right hu hx.le,hg,hx]

end Patterns.Weighted.AxisFlow
