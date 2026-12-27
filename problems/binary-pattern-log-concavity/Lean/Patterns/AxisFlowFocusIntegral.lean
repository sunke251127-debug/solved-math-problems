import Patterns.AxisFlowFocusPower

/-!
# A count error proportional to one plus the profile

Integrate the count bound from ten to the end
of the first sector. The same calculation covers
the curvature and the skew coordinate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.focus_track (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hu : 10 ≤ u)
    (ht : (c.p:ℝ)*u ≤ 2*waveSD c z x) (d : ArcSide) (w : WavePart) :
    |h.track d w .count u| ≤ branchCost c+
      5/10^14*focusBudget (focusDrift c z x)*(10/u)^42 := by
  have hp : 0 < u := by linarith only [hu]
  have hd := h.sd_pos
  have hv : (c.p:ℝ)*|u/waveSD c z x| ≤ 2 := by
    rw [abs_of_pos (div_pos hp hd),← mul_div_assoc,div_le_iff₀ hd]
    exact ht
  have ha : 10 ≤ waveSD c z x*(u/waveSD c z x) := by
    rwa [mul_div_cancel₀ _ hd.ne']
  have hh := h.focus_tail hr hv he ha d w
  rw [mul_div_cancel₀ _ hd.ne'] at hh
  apply (Complex.abs_re_le_norm _).trans
  exact track_divide hp hh le_rfl

theorem SaddlePoint.focus_outer (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hv : 10 ≤ v)
    (ht : (c.p:ℝ)*v ≤ 2*waveSD c z x) (d : ArcSide) (w : WavePart) :
    |∫ u in (10:ℝ)..v, h.track d w .count u| ≤ 6/10^11*(1+focusDrift c z x^2) := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hb : 0 ≤ 5/10^14*focusBudget (focusDrift c z x) := by
    unfold focusBudget
    positivity
  have hh := track_major hv hb (x:=branchCost c) (f:=h.track d w .count)
    (fun u hu hl => h.focus_track hr he hu
      ((mul_le_mul_of_nonneg_left hl hp.le).trans ht) d w)
  have hu : v ≤ ((c.k:ℝ)+3)/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,h.sd_bound hr]
  have hc : (v-10)*branchCost c ≤ 5/10^14 := by
    rw [branchCost,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hu]
  unfold focusBudget at hh
  linarith only [hh,hc,sq_nonneg (focusDrift c z x)]

end Patterns.Weighted.AxisFlow
