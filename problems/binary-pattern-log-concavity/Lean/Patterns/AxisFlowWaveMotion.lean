import Patterns.AxisFlowWaveGain
import Patterns.AxisFlowSaddleLimit
import Patterns.AxisFlowWaveMode

/-!
# A cutoff-free bound for the normalized shift

The lower bound on the tenth power product
prevents a small radius from making the scaled
shift unbounded at fixed score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ} {X Y U V A B D J H M S Z : ℂ}

theorem wave_power_floor (hx : 0 < x) (hu : x < 1) (hw : 0 < w)
    (he : 1 < w^10*x^p) : 1 < w*x^(p/10) := by
  have ht : 1 < (w*x^(p/10))^10 := by
    rw [mul_pow,← pow_mul]
    exact he.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hu.le (by omega : p/10*10 ≤ p)) (by positivity))
  exact lt_of_not_ge fun h => ht.not_ge (pow_le_one₀ (by positivity) h)

theorem wave_width (hp : 55 ≤ p) (hx : 0 < x) (hu : x < 1) (hw : 0 < w)
    (he : 1 < w^10*x^p) : (p:ℝ) ≤ 12*w*Density.geom x := by
  have hr : (p:ℝ) ≤ 12*↑(p/10:ℕ) := by exact_mod_cast (by omega : p ≤ 12*(p/10))
  have hd := (wave_power_floor hx hu hw he).le
  have hi : (↑(p/10:ℕ):ℝ)*x^(p/10)*(1-x) ≤ x := by
    apply (step_lower (p/10) hx hu).trans
    exact mul_le_of_le_one_right hx.le (sub_le_self _ (by positivity))
  rw [Density.geom,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hi hw.le,
    mul_le_mul_of_nonneg_right hd (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p/10)) (sub_pos.mpr hu).le),
    mul_le_mul_of_nonneg_right hr (sub_pos.mpr hu).le]

theorem wave_scale_le (c : Center) : saddleScale c ≤ c.k+3 := by
  have h := (wave_order c (i:=c.k+1) le_rfl).2.2
  linarith only [h,saddle_scale_sq c,sq_nonneg (saddleScale c-1),Nat.cast_nonneg (α:=ℝ) c.k]

theorem SaddlePoint.move_bound (h : SaddlePoint c z x) (hr : h.range) (d : ArcSide)
    (hn : ‖X‖ = x) :
    waveDecay x X*‖waveMove d c x X‖ ≤ 24*((c.k:ℝ)+3)^2 := by
  have hx := h.center.1.1
  have hu := h.center.1.2
  have hw := (wave_decay hu hn).1
  have ht := wave_width hr.1 hx hu (by positivity) (h.power hr)
  have hb : (c.p:ℝ)*(waveDecay x X*‖d.phase x X-1‖) ≤ 24*((c.k:ℝ)+3) := by
    linarith only [mul_le_mul_of_nonneg_right ht
        (show 0 ≤ waveDecay x X*‖d.phase x X-1‖ by positivity),
      mul_le_mul_of_nonneg_left (wave_phase_bound d hx hu hn)
        (show 0 ≤ (c.k:ℝ)+2 by positivity)]
  have hs := saddle_scale_pos c
  rw [waveMove,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ (c.p:ℝ)*saddleScale c)]
  linarith only [mul_le_mul_of_nonneg_right hb hs.le,
    mul_le_mul_of_nonneg_left (wave_scale_le c) (show 0 ≤ (c.k:ℝ)+3 by positivity)]

end Patterns.Weighted.AxisFlow
