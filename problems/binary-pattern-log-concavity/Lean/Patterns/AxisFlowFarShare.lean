import Patterns.AxisFlowFarWindow

/-!
# The share at high weights

Retaining the share squared on the right gives
a radius restriction when the product of the
slot count and the share is small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_share (hp : 2 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    1-Density.share p x z^2 ≤ 4*z*x^(p-2)*Density.share p x z^2 := by
  have hw := monomer_floor (by omega : 1 ≤ p) hx hu
  obtain ⟨he,hf⟩ := Density.share_bounds (by omega : 0 < p) hx hu hz
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hw 2)
    (sub_nonneg.mpr (show Density.share p x z^2 ≤ 1 from pow_le_one₀ he.le hf.le))).trans_eq
  rw [← thin_identity p hx hz,show x^p = x^(p-2)*x^2 by rw [← pow_add,Nat.sub_add_cancel hp]]
  ring

theorem FarCandidate.share_bounds (h : FarCandidate P K c z x b) :
    1/10^58 ≤ Density.share c.p x z ∧ Density.share c.p x z < 1 := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hz := h.data.weight
  have hw := h.width
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hh hz
  refine ⟨le_of_sq_le_sq ?_ he.le,hf⟩
  have ht := mul_le_of_le_one_right (by positivity : 0 ≤ 4*z)
    (show x^(c.p-2) ≤ 1 from pow_le_one₀ hx.le hh.le)
  have hm : 4*z*x^(c.p-2) ≤ 4*10^114 := by linarith only [ht,h.weight]
  linarith only [far_share (by omega : 2 ≤ c.p) hx hh hz,
    mul_le_mul_of_nonneg_right hm (sq_nonneg (Density.share c.p x z))]

theorem FarCandidate.small_spread (h : FarCandidate P K c z x b) (hu : x ≤ 1/1000000000) :
    Density.spread c.p x (Density.share c.p x z) ≤ 5*x := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  have hw := h.width
  have hz := h.data.weight
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh hz
  have ht := pow_le_pow_of_le_one hx.le hh.le (show 16 ≤ c.p-2 by omega)
  have hm := pow_le_pow_left₀ hx.le hu 15
  have ha : 1-Density.share c.p x z ≤ x/10000 := by
    linarith only [power_share (by omega : 2 ≤ c.p) hx hh hz,
      mul_le_mul h.weight ht (by positivity) (by positivity),mul_le_mul_of_nonneg_right hm hx.le,hx]
  have hb : Density.share c.p x z*(1-Density.share c.p x z^2) ≤ x/5000 := by
    linarith only [ha,sq_nonneg (1-Density.share c.p x z),
      mul_le_of_le_one_left
        (sub_nonneg.mpr (show Density.share c.p x z^2 ≤ 1 from pow_le_one₀ he.le hf.le)) hf.le]
  have hd := pow_le_pow_left₀ (abs_nonneg _) (broad_loss hp hx hh h.data.small) 2
  rw [sq_abs,Nat.cast_ofNat] at hd
  have hg := angle_spread hp hx hh hz
  rw [angleExtra] at hg
  linarith only [hg,mul_le_mul hb hd (sq_nonneg _) (by positivity),
    (angle_geo_range hx (by linarith only [hu])).2.1,hx]

end Patterns.Weighted.AxisFlow
