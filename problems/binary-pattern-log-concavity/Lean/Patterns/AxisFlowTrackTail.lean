import Patterns.AxisFlowTrackMajorant

/-!
# An integrable bound for the full readings

All nine real readings have the same majorant on
the part of the positive interval past ten for which
the width times the angle is at most two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real ComplexConjugate

theorem track_divide (ht : 0 < t)
    (ha : (x-y)*(t/10)^46 ≤ 5/10^14*g)
    (hb : g ≤ q*(t/10)^4) :
    x ≤ y+5/10^14*q*(10/t)^42 := by
  have hh := ha.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [show (46:ℕ)=42+4 from rfl,pow_add,← mul_assoc,← mul_assoc (5/10^14:ℝ),
    mul_le_mul_iff_left₀ (by positivity : 0 < (t/10)^4)] at hh
  rw [add_comm,← sub_le_iff_le_add,show (10:ℝ)/t = (t/10)⁻¹ by rw [inv_div],
    inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact hh

theorem SaddlePoint.track_tail (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hu : 10 ≤ u)
    (ht : (c.p:ℝ)*u ≤ 2*waveSD c z x) (d : ArcSide) (m : WaveMode) (w : WavePart) :
    |h.track d w m u| ≤ branchCost c+
      5/10^14*trackBudget (trackRatio c z x)*(10/u)^42 := by
  have hp : 0 < u := by linarith only [hu]
  have hd := h.sd_pos
  have hv : (c.p:ℝ)*|u/waveSD c z x| ≤ 2 := by
    rw [abs_of_pos (div_pos hp hd),← mul_div_assoc,div_le_iff₀ hd]
    exact ht
  have ha : 10 ≤ |waveSD c z x*(u/waveSD c z x)| := by
    rwa [mul_div_cancel₀ _ hd.ne',abs_of_pos hp]
  have hh := h.mark_tail hr hv he ha d m w
  rw [mul_div_cancel₀ _ hd.ne'] at hh
  apply (Complex.abs_re_le_norm _).trans
  exact track_divide hp hh (h.track_ceiling hu)

end Patterns.Weighted.AxisFlow
