import Mathlib.Analysis.Real.Pi.Bounds
import Patterns.AxisFlowTrackRadius
import Patterns.AxisFlowCoreBox

/-!
# The retained interval contains the central window

Both branches of the angular cutoff cover
at least eighteen units after rescaling.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

theorem SaddlePoint.track_lower (h : SaddlePoint c z x) (hr : CoreScope c z x) :
    18 ≤ trackEnd c z x := by
  obtain ⟨hp,hk,_,_,_,_,ht⟩ := hr
  obtain ⟨hx,hu⟩ := h.center.1
  have hs : (278:ℝ) ≤ slotsAt c := by exact_mod_cast hk.trans (slot_range c).1
  have hm : 64 ≤ (slotsAt c:ℝ)*x := (track_radius hk hp hx hu ht).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (slot_range c).1) hx.le)
  have hd := h.sd_pos
  have hv := sub_pos.mpr hu
  have he : 8 ≤ waveSD c z x*(1-x) := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (by norm_num : (8:ℝ)^2 ≤ 64).trans (hm.trans h.sd_lower)
  have hg : 16*Real.sqrt x ≤ waveSD c z x*(1-x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (16:ℝ),Real.sq_sqrt hx.le]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hs] : (16:ℝ)^2 ≤ slotsAt c)
      hx.le).trans h.sd_lower
  rw [trackEnd,waveSpan,mul_min_of_nonneg _ _ hd.le,le_min_iff]
  constructor
  · linarith only [he,mul_pos hd hx,mul_le_mul_of_nonneg_left Real.pi_gt_three.le hd.le]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ π),
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg x)]

end Patterns.Weighted.AxisFlow
