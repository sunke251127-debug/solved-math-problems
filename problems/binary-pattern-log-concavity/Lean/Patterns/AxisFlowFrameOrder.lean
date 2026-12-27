import Patterns.AxisFlowFrameTime

/-!
# Factoring the free powers at a real radius

Use a single copy of the circle variable to
avoid negative exponents for the zero offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

theorem frame_free (X : ℂ) (s a : ℕ) :
    arcFree s a X*X=X^a*waveG X^(s+1) := by
  rw [arcFree,waveG,div_pow,pow_add X a s,pow_succ X s]
  simp only [div_eq_mul_inv]
  ring

theorem frame_free_real (hx : 0 < x) (hu : x < 1) (s a : ℕ) :
    (‖arcFree s a (x:ℂ)‖:ℂ) = arcFree s a (x:ℂ) := by
  have ht : arcFree s a (x:ℂ) = ↑(x^(a+s)*(1/(1-x)^(s+1))) := by
    unfold arcFree
    push_cast <;> rfl
  have hh := sub_pos.mpr hu
  rw [ht,Complex.norm_of_nonneg (by positivity)]

theorem frame_free_ratio (hx : 0 < x) (hu : x < 1) (s a : ℕ) (t : ℝ) :
    arcFree s a (arcPoint x t)*phaseUnit t =
      arcFree s a (x:ℂ)*phaseUnit t^a*phaseFree x t^(s+1) := by
  have hg := Complex.ofReal_ne_zero.mpr (Density.geom_pos hx hu).ne'
  have hv : waveG (arcPoint x t) = waveG x*phaseFree x t := by
    rw [wave_g_real,phaseFree,mul_div_cancel₀ _ hg]
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx.ne')
  rw [mul_assoc,mul_comm (phaseUnit t),show (x:ℂ)*phaseUnit t = arcPoint x t from rfl,
    frame_free,hv,mul_pow,show arcPoint x t^a = (x:ℂ)^a*phaseUnit t^a from mul_pow _ _ _,
    show arcFree s a (x:ℂ)*phaseUnit t^a*phaseFree x t^(s+1)*x =
      arcFree s a (x:ℂ)*x*phaseUnit t^a*phaseFree x t^(s+1) by ring,frame_free]
  ring

theorem SaddlePoint.frame_free (h : SaddlePoint c z x) (s : ℕ) (t : ℝ) :
    arcFree s (offset c) (arcPoint x t)*arcPhase c.n t =
      arcFree s (offset c) x*phaseFree x t^(s+1)*frameClock c.p x z t^(slotsAt c) := by
  apply mul_left_cancel₀ (frame_unit_ne t)
  rw [← mul_assoc,mul_comm (phaseUnit t),frame_free_ratio h.center.1.1 h.center.1.2]
  have hh := h.clock t
  linear_combination arcFree s (offset c) (x:ℂ)*phaseFree x t^(s+1)*hh

end Patterns.Weighted.AxisFlow
