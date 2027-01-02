import Patterns.AxisFlowBellThreshold

/-!
# Pointwise comparison on the whole central interval

The error is the sum of a fixed cost for the
second branch and an integrable polynomial
times a Gaussian for the first branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def bellMajor (u : ℝ) := bellPoly u*u*bellWeight u

theorem SaddlePoint.bell_point (h : SaddlePoint c z x) (hr : h.range)
    (hn : 400000*(c.p:ℝ) ≤ waveSD c z x) (he : 1/4 ≤ Density.share c.p x z)
    (hq : 0 ≤ q) (hl : q ≤ 1) (hu : 0 ≤ u) (hw : u ≤ 10) (d : ArcSide) :
    |h.focus d q u-bellTarget q (Density.profile c.p x z) (Density.share c.p x z) u| ≤
      (1+Density.profile c.p x z)/400000*bellMajor u+3/10^16 := by
  have hd := h.sd_pos
  have ht : 0 ≤ u/waveSD c z x := div_nonneg hu hd.le
  have ha : (c.p:ℝ)*(u/waveSD c z x) ≤ u/400000 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right hn hu]
  obtain ⟨A,B,hh⟩ := phase_roots c.p x (Density.share c.p x z) (u/waveSD c z x)
  have hb : BellWindow h (u/waveSD c z x) A B :=
    ⟨hr,ht,by linarith only [ha,hw],by rwa [mul_div_cancel₀ _ hd.ne'],hh⟩
  have hf := hb.real hq hl he d
  dsimp only at hf
  rw [mul_div_cancel₀ _ hd.ne'] at hf
  rw [← h.drift_profile]
  apply hf.trans
  refine add_le_add ?_ le_rfl
  have hp : 0 ≤ bellPoly u := by unfold bellPoly; positivity
  have hv : 0 ≤ bellWeight u := (Real.exp_pos _).le
  unfold bellError bellMajor
  linarith only [mul_le_mul_of_nonneg_right ha
    (show 0 ≤ bellPoly u*(1+focusDrift c z x^2)*bellWeight u by positivity)]

end Patterns.Weighted.AxisFlow
