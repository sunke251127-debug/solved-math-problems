import Patterns.AxisFlowMarkShift
import Patterns.AxisFlowMarkLine

/-!
# A uniform quadratic bound after cancellation

The marked step removes the linear term from
the displacement. Multiplying by the slot count
now produces the square of the standardized angle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem wave_main_factor (d : ArcSide) (c : Center) (x z : ℝ) (X D : ℂ) :
    waveMain d c z x X D =
      (slotsAt c:ℂ)*(waveLine c.p x X D +
        (slopeMove c.p x (Density.share c.p x z):ℂ)*((d.orient:ℂ)*(d.phase x X-1))) := by
  unfold waveMain waveShift
  push_cast
  ring

theorem SaddlePoint.main_bound (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (hh : PhysicalPair c.p x z t U V) (d : ArcSide) :
    ‖waveMain d c z x (arcPoint x t) (U-V)‖ ≤ 18*(waveSD c z x*t)^2 := by
  have hl := h.line_control hr ht hh
  have hs := (mark_orient d h.center.1.1 t).scale (slopeMove c.p x (Density.share c.p x z))
  have he := (hl.add hs).error
  rw [mul_one,neg_add_cancel,Complex.ofReal_zero,mul_zero,sub_zero,abs_of_pos h.move] at he
  have hd := h.shift_speed hr
  have hv : 0 ≤ Density.spread c.p x (Density.share c.p x z) :=
    by linarith only [hd,h.move]
  rw [wave_main_factor,norm_mul,Complex.norm_natCast,mul_pow,h.sd_square]
  linarith only [mul_le_mul_of_nonneg_left he (slots_pos c).le,
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (slotsAt c:ℝ)*t^2),
    mul_nonneg hv (by positivity : 0 ≤ (slotsAt c:ℝ)*t^2)]

theorem SaddlePoint.offset_bound (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (hh : PhysicalPair c.p x z t U V) (d : ArcSide) :
    ‖waveOffset d c z x (arcPoint x t) (U-V)‖ ≤ 18*(waveSD c z x*t)^2+20 := by
  rw [waveOffset]
  apply (norm_add_le _ _).trans
  apply add_le_add (h.main_bound hr ht hh d)
  have he := h.free_bound hr 0 (arc_norm h.center.1.1.le t)
  simp only [Nat.cast_zero,zero_add,mul_one] at he
  rw [mul_assoc,norm_mul,Complex.norm_of_nonneg (wave_extra c).1]
  exact (mul_le_mul (wave_extra c).2 he (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

end Patterns.Weighted.AxisFlow
