import Patterns.AxisFlowSlopeTailPower

/-!
# Integrating the slope tail beyond ten standard deviations

Before changing the scale, divide the majorant by the
normalizer of the selected mode. This allows use of
the original integral with no change of variables.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

open scoped Real

theorem SaddlePoint.slope_track (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hu : 10 ≤ u)
    (ht : (c.p:ℝ)*u ≤ 2*waveSD c z x) (o : ArcSide) (m : WaveMode) (w : WavePart) :
    |h.track o w m u| ≤ branchCost c+5/10^14*(trackBudget 4/m.normalizer c z x)*(10/u)^42 := by
  have hp : 0 < u := by linarith only [hu]
  have hd := h.sd_pos
  have hv : (c.p:ℝ)*|u/waveSD c z x| ≤ 2 := by
    rw [abs_of_pos (div_pos hp hd),← mul_div_assoc,div_le_iff₀ hd]
    exact ht
  have ha : 10 ≤ waveSD c z x*(u/waveSD c z x) := by rwa [mul_div_cancel₀ _ hd.ne']
  have hh := h.slope_tail hr hk hv (h.thin_exclude hr hk).le ha o m w
  rw [mul_div_cancel₀ _ hd.ne'] at hh
  apply (Complex.abs_re_le_norm _).trans
  exact track_divide hp hh le_rfl

theorem slope_tail_cost (hb : w ≤ 5/10^14) (hn : 0 < y) (hu : y ≤ 1)
    (hh : x ≤ w+5/10^14*(trackBudget 4/y)*(10/41)) :
    x ≤ trackCost 4/y := by
  rw [le_div_iff₀ hn]
  have hv := mul_le_mul_of_nonneg_right hh hn.le
  have ht := mul_le_mul hb hu hn.le (by norm_num)
  rw [add_mul,show 5/10^14*(trackBudget 4/y)*(10/41)*y =
    5/10^14*trackBudget 4*(10/41) by field_simp <;> ring] at hv
  unfold trackCost
  linarith only [ht,hv]

theorem SaddlePoint.slope_outer (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hv : 10 ≤ v)
    (ht : (c.p:ℝ)*v ≤ 2*waveSD c z x) (o : ArcSide) (m : WaveMode) (w : WavePart) :
    |∫ t in (10:ℝ)..v, h.track o w m t| ≤ trackCost 4/m.normalizer c z x := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  obtain ⟨hn,hu⟩ := h.normalizer_le hr hk m
  have hb : 0 ≤ 5/10^14*(trackBudget 4/m.normalizer c z x) := by unfold trackBudget; positivity
  have hh := track_major hv hb (x:=branchCost c) (f:=h.track o w m)
    (fun u ha hl => h.slope_track hr hk ha ((mul_le_mul_of_nonneg_left hl hp.le).trans ht) o m w)
  have hl : v ≤ ((c.k:ℝ)+3)/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,h.sd_bound hr]
  apply slope_tail_cost _ hn hu hh
  rw [branchCost,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hl]

end Patterns.Weighted.AxisFlow
