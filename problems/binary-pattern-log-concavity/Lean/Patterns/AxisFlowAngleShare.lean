import Patterns.AxisFlowAngleUnit

/-!
# Variance and share on the tiny circle

Width three has a small extra contribution of
order zx. At all other widths greater than one
the geometric term alone gives the required bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_three_spread (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 0 < z) (ht : z ≤ 1187800) :
    Density.spread 3 x (Density.share 3 x z) ≤ Density.share 3 x z ∧
    Density.spread 3 x (Density.share 3 x z) ≤ 1/100 := by
  have hh : x < 1 := by linarith only [hu]
  have hd := power_share (by decide : 2 ≤ 3) hx hh hz
  rw [show 3-2=(1:ℕ) by decide,pow_one] at hd
  have hw : 1-Density.share 3 x z ≤ 1/100 := by
    linarith only [hd,mul_le_mul ht hu hx.le (by norm_num)]
  obtain ⟨he,hf⟩ := Density.share_bounds (by decide : 0 < 3) hx hh hz
  have hm : Density.share 3 x z*(1-Density.share 3 x z^2) ≤ 2/100 := by
    linarith only [hw,sq_nonneg (1-Density.share 3 x z),mul_le_of_le_one_left
      (show 0 ≤ 1-Density.share 3 x z^2 from sub_nonneg.mpr (pow_le_one₀ he.le hf.le)) hf.le]
  have ha := angle_spread (by decide : 0 < 3) hx hh hz
  rw [angleExtra] at ha
  have h₀ := angle_odd_loss (p:=3) (.inr rfl) hx (by linarith only [hu])
  have hg := (angle_geo_range hx (by linarith only [hu])).2.1
  constructor <;> linarith only [ha,hg,hw,hu,mul_le_mul hm h₀ (sq_nonneg _) (by norm_num)]

theorem angle_spread_share (hp : 0 < p) (hw : p ≤ 54) (hx : 0 < x)
    (hu : x ≤ 1/1000000000) (hz : 1 < z) (ht : z ≤ 1187800) :
    Density.spread p x (Density.share p x z) ≤ Density.share p x z ∧
    Density.spread p x (Density.share p x z) ≤ 1/100 := by
  have hh : x < 1 := by linarith only [hu]
  have hz' := zero_lt_one.trans hz
  by_cases ho : p=1 ∨ p=3
  · rcases ho with rfl|rfl
    · exact angle_unit_spread hx hu hz ht
    exact angle_three_spread hx hu hz' ht
  have hl : x ≤ 1/1000 := by linarith only [hu]
  have he := compact_share (by omega : 2 ≤ p) hx hh hz' ht
  have hg := (angle_geo_range hx hl).2.1
  have hm : angleExtra p x (Density.share p x z) ≤ phaseVar x/10 := by
    rcases (by omega : p=2 ∨ 4 ≤ p) with h|h
    · subst p
      obtain ⟨hf,hd⟩ := Density.share_bounds (by decide : 0 < 2) hx hh hz'
      exact angle_two hx hl hf hd
    exact angle_large h hw hx hu hz' ht
  constructor <;> linarith only [angle_spread hp hx hh hz',he,hg,hm,hu]

end Patterns.Weighted.AxisFlow
