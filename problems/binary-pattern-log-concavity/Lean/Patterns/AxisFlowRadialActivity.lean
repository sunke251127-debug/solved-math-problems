import Patterns.AxisFlowRadialTail

/-!
# An activity lower bound from the profile

A speed of at least 1.999 times the width makes the
mixture part of the variance necessary. This prevents
the ordinary fraction from approaching one too quickly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure

variable {p k r : ℕ} {c : Center} {x z a b q d e m v f s g w y u t : ℝ}

theorem RadialData.variance_pos (h : RadialData a b q d e) : 0 < radialVar a b q d e :=
  pos_of_mul_pos_right ((sq_nonneg _).trans_lt h.test) (by norm_num)

theorem RadialData.rest (h : RadialData a b q d e) (hq : 320*q ≤ radialFree a b) :
    39/5*a^2 ≤ 1-e^2 := by
  have hm := pow_le_pow_left₀ (mul_nonneg (by norm_num) h.width_pos.le) (h.speed_floor hq) 2
  have he : 0 ≤ 1-e^2 := sub_nonneg.mpr (pow_le_one₀ h.share.le h.lt.le)
  have hs := mul_le_mul (mul_le_of_le_one_left he h.lt.le)
    (pow_le_pow_left₀ h.pos.le h.half 2) (sq_nonneg _) he
  have ht := (mul_le_of_le_one_left h.tile h.lt.le).trans h.tile_le
  have hv := h.test
  unfold radialVar radialFixed radialMix at hv
  linarith only [hm,hv,hs,ht,h.free_le,sq_nonneg a]

theorem radial_words (hp : 0 < p) (x : ℝ) :
    Density.words p x = x*(p:ℝ)*width p x*(1-x^p) := by
  rw [mul_assoc x (p:ℝ),radial_width hp]
  by_cases hx : x = 1
  · simp [hx,Density.words]
  have hu : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  unfold Density.words Density.geom
  field_simp <;> ring

theorem radial_activity (hp : 2 ≤ p) (hx : 0 < x) (hz : 0 < z) :
    4*(z/(p:ℝ)^2)*x^(p-2)*Density.share p x z^2 =
      (1-Density.share p x z^2)*width p x^2*(1-x^p)^2 := by
  have hn : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hh := thin_identity p hx hz
  rw [radial_words (by omega : 0 < p)] at hh
  have he : x^(p-2)*x^2 = x^p := by rw [← pow_add,Nat.sub_add_cancel hp]
  apply mul_right_cancel₀ (show x^2*(p:ℝ)^2 ≠ 0 by positivity)
  calc
    _ = 4*z*(x^(p-2)*x^2)*Density.share p x z^2 := by field_simp <;> ring
    _ = _ := by rw [he,hh]; ring

end Patterns.Weighted.AxisFlow
