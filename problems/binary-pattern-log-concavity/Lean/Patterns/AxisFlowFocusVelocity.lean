import Patterns.AxisFlowFocusContact

/-!
# Measuring the count with the saddle speed

Divide the actual mean length per slot by the
standard deviation of that slot. Its square is
the pressure profile. No upper bound on this
ratio is assumed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def focusDrift (c : Center) (z x : ℝ) :=
  saddleScale c*AxisPressure.speed c.p z x/waveSD c z x

theorem SaddlePoint.focus_speed (h : SaddlePoint c z x) :
    0 < AxisPressure.speed c.p z x := by
  rw [h.center.2]
  exact div_pos (by positivity) (slots_pos c)

theorem SaddlePoint.drift_pos (h : SaddlePoint c z x) :
    0 < focusDrift c z x :=
  div_pos (mul_pos (saddle_scale_pos c) h.focus_speed) h.sd_pos

theorem SaddlePoint.drift_mul (h : SaddlePoint c z x) (t : ℝ) :
    focusDrift c z x*(waveSD c z x*t) = saddleScale c*(AxisPressure.speed c.p z x*t) := by
  rw [focusDrift,← mul_assoc,div_mul_cancel₀ _ h.sd_pos.ne',mul_assoc]

theorem SaddlePoint.drift_square (h : SaddlePoint c z x) :
    (focusDrift c z x)^2 =
      (AxisPressure.speed c.p z x)^2/Density.spread c.p x (Density.share c.p x z) := by
  rw [focusDrift,div_pow,mul_pow,saddle_scale_sq,h.sd_square,
    mul_div_mul_left _ _ (slots_pos c).ne']

theorem SaddlePoint.drift_profile (h : SaddlePoint c z x) :
    (focusDrift c z x)^2 = Density.profile c.p x z := h.drift_square

theorem focus_scale (hk : 278 ≤ c.k) : 16 ≤ saddleScale c := by
  have hh : (278:ℝ) ≤ slotsAt c := by exact_mod_cast hk.trans (slot_range c).1
  apply le_of_sq_le_sq _ (saddle_scale_pos c).le
  rw [saddle_scale_sq]
  linarith only [hh]

end Patterns.Weighted.AxisFlow
