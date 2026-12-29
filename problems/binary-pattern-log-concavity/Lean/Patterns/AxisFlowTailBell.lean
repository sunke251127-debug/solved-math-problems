import Patterns.AxisFlowTailHeight

/-!
# Central errors with the actual standard deviation

Keep the improved bound on width divided by standard
deviation through the Gaussian integral. The two
losses, including the truncation at ten, are small
enough for a relative comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

open scoped Real

theorem SaddlePoint.tail_point (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (hz : z/(c.p:ℝ)^2 ≤ 2000)
    (he : 1/4 ≤ Density.share c.p x z) (hq : 0 ≤ q) (hl : q ≤ 1)
    (hu : 0 ≤ u) (hw : u ≤ 10) (d : ArcSide) :
    |h.focus d q u-bellTarget q (Density.profile c.p x z) (Density.share c.p x z) u| ≤
      (1+Density.profile c.p x z)/225/400000*bellMajor u+3/10^16 := by
  have hd := h.sd_pos
  have ht : 0 ≤ u/waveSD c z x := div_nonneg hu hd.le
  have ha : (c.p:ℝ)*(u/waveSD c z x) ≤ u/90000000 := by
    rw [show (c.p:ℝ)*(u/waveSD c z x)=u*((c.p:ℝ)/waveSD c z x) by ring]
    linarith only [mul_le_mul_of_nonneg_left (h.tail_frequency hr hk hz) hu]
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

theorem tail_integral {F : ℝ → ℝ} (he : 1/4 ≤ e) (hf : e < 1)
    (hq : 0 ≤ q) (hg : 9/25 ≤ g) (hl : q ≤ (1-1/12000)*g) (hc : Continuous F)
    (hh : ∀ u, 0 ≤ u → u ≤ 10 →
      |F u-bellTarget q g e u| ≤ (1+g)/225/400000*bellMajor u+3/10^16) :
    69/10^12*(1+g)*π < (∫ u in (0:ℝ)..10, F u) := by
  have ht := bell_target_lower he hf hq (by linarith only [hg,hl] : q ≤ g)
  have hn : 0 ≤ 1+g := by linarith only [hg]
  have hb := bell_difference (x:=(1+g)/225) hc (bell_target_continuous q g e) (by positivity) hh
  have hp := mul_le_mul_of_nonneg_left Real.pi_lt_four.le
    (by positivity : 0 ≤ 69/10^12*(1+g))
  linarith only [ht,hb,hp,hg,hl]

end Patterns.Weighted.AxisFlow
