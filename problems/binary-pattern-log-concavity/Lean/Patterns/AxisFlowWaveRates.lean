import Patterns.AxisFlowWaveParameters

/-!
# Bounds for the centered mark and the fixed-fraction speed

The centered polynomial is controlled directly
by the ordinary weight. The speed bound keeps
a factor of the geometric mean to cancel the
apparent growth at small radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem SaddlePoint.j_bound (h : SaddlePoint c z x) (hr : h.range) (hn : ‖X‖ = x) :
    ‖waveJ c.p x X‖ ≤ 8*Density.root c.p z x := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hp : 0 < c.p := (show 0 < c.p from c.hp)
  have hw := Density.words_pos hp hx hu
  unfold waveJ
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [wave_words_le hp hx hu h.weight,
    mul_le_mul_of_nonneg_left (wave_cost_norm c.p hx hu hn) (abs_nonneg (saddleTilt c.p x)),
    mul_le_mul_of_nonneg_left (wave_steps_norm c.p hu hn) (abs_nonneg (waveRate c.p x)),
    mul_le_mul_of_nonneg_right (h.tilt_bound hr) hw.le,
    mul_le_mul_of_nonneg_right (h.rate_bound hr) hw.le]

theorem fixed_spread_upper (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    fixedSpread p x (Density.share p x z) ≤ 2*Density.geom x*(1+Density.geom x) := by
  have hm := (Density.share_bounds hp hx hu hz).2
  have hv := Density.variance_nonneg hp hx hu
  have ht : Density.variance p x ≤ Density.geom x*(1+Density.geom x) := by
    unfold Density.variance
    have hg := Density.geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le hu hp.ne')
    exact sub_le_self _ (by positivity)
  unfold fixedSpread
  linarith only [ht,mul_le_mul_of_nonneg_right hm.le hv]

theorem SaddlePoint.beta_bound (h : SaddlePoint c z x) (hr : h.range) :
    slopeMove c.p x (Density.share c.p x z) ≤ 9*Density.geom x := by
  have hp : 0 < c.p := (show 0 < c.p from c.hp)
  have hg := Density.geom_pos h.center.1.1 h.center.1.2
  have hd := h.loss
  rw [slopeMove,div_le_iff₀ (by positivity)]
  apply (fixed_spread_upper hp h.center.1.1 h.center.1.2 h.weight).trans
  have hl : 1+Density.geom x ≤ 9*saddleLoss c.p x := by
    linarith only [h.geom_bound hr,h.loss_floor hr,Nat.cast_nonneg (α:=ℝ) c.p]
  linarith only [mul_le_mul_of_nonneg_left hl hg.le]

end Patterns.Weighted.AxisFlow
