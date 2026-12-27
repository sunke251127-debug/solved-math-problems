import Patterns.AxisFlowMarkBound

/-!
# Trading four powers for the amplitude

The width divided by the square root of the
per-slot spread is the only parameter in the
remaining envelope.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

def trackRatio (c : Center) (z x : ℝ) :=
  saddleScale c*c.p/waveSD c z x

def trackBudget (q : ℝ) := 2*(1+20*q)^2*(1874+150*q)

theorem SaddlePoint.track_ratio_pos (h : SaddlePoint c z x) : 0 < trackRatio c z x :=
  div_pos (mul_pos (saddle_scale_pos c) (Nat.cast_pos.mpr c.hp)) h.sd_pos

theorem SaddlePoint.track_ratio (h : SaddlePoint c z x) :
    trackRatio c z x = (c.p:ℝ)/Real.sqrt (Density.spread c.p x (Density.share c.p x z)) := by
  rw [trackRatio,waveSD,mul_div_mul_left _ _ (saddle_scale_pos c).ne']

theorem track_polynomial (hq : 0 ≤ q) (ht : 1 ≤ t) :
    2*(1+2*(q*(10*t)))^2*(18*(10*t)^2+74+15*(q*(10*t))) ≤ trackBudget q*t^4 := by
  have hp := zero_lt_one.trans_le ht
  have hh : t ≤ t^2 := by rw [sq]; exact le_mul_of_one_le_right hp.le ht
  have ha : 1+2*(q*(10*t)) ≤ (1+20*q)*t := by linarith only [ht]
  have hb : 18*(10*t)^2+74+15*(q*(10*t)) ≤ (1874+150*q)*t^2 := by
    linarith only [ht,hh,mul_le_mul_of_nonneg_left hh hq]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2)
    (by norm_num : (0:ℝ) ≤ 2)) hb (by positivity) (by positivity)).trans_eq
  unfold trackBudget
  ring

theorem SaddlePoint.track_ceiling (h : SaddlePoint c z x) (hu : 10 ≤ u) :
    markCeiling c z x (u/waveSD c z x) ≤ trackBudget (trackRatio c z x)*(u/10)^4 := by
  have hp : 0 < u := by linarith only [hu]
  have hd := h.sd_pos
  have he : markWidth c (u/waveSD c z x)=trackRatio c z x*u := by
    rw [markWidth,abs_of_pos (div_pos hp hd),trackRatio]
    ring
  rw [markCeiling,markSize,he,mul_div_cancel₀ _ hd.ne']
  have hh := track_polynomial h.track_ratio_pos.le (show 1 ≤ u/10 by linarith only [hu])
  rw [mul_div_cancel₀ _ (by norm_num : (10:ℝ) ≠ 0)] at hh
  exact hh

end Patterns.Weighted.AxisFlow
