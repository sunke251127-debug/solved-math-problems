import Patterns.AxisFlowFocusIntegral

/-!
# A necessary test on one bounded interval

Use the sharper count error before dividing by
the central count. The right side is independent
of the width at a fixed pressure profile.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.focus_read (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z)
    (hq : OuterSmall c.k (waveCut x (outerAngle c.p))) (d : ArcSide) (w : WavePart) :
    |w.read (h.full d .count)-h.centralTrack d .count w| ≤
      23/10^12*(1+focusDrift c z x^2) := by
  have ht : 0 ≤ 6/10^11*(1+focusDrift c z x^2) := by positivity
  apply (h.central_bound hr hq ht d .count w
    (fun _ hv hl => h.focus_outer hr he hv hl d w)).trans
  have hh := div_le_div_of_nonneg_left ht (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  linarith only [hh,sq_nonneg (focusDrift c z x)]

theorem SaddlePoint.focus_test (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z)
    (hq : OuterSmall c.k (waveCut x (outerAngle c.p)))
    (d : ArcSide) (hb : 0 ≤ q) (hl : q ≤ 1)
    (hh : 2*(h.full d .count).curv ≤ q*(h.full d .count).mid) :
    2*h.centralTrack d .count .curv-q*h.centralTrack d .count .mid ≤
      69/10^12*(1+focusDrift c z x^2) := by
  have ha := (abs_le.mp (h.focus_read hr he hq d .curv)).1
  have hm := (abs_le.mp (h.focus_read hr he hq d .mid)).2
  simp only [WavePart.read] at ha hm
  linarith only [ha,hh,mul_le_mul_of_nonneg_left hm hb,
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1+focusDrift c z x^2)]

theorem SaddlePoint.focus_large (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hk : 5000000 ≤ c.k) (d : ArcSide) :
    2*h.centralTrack d .count .curv-h.centralTrack d .count .mid ≤
      69/10^12*(1+focusDrift c z x^2) := by
  simpa only [one_mul] using h.focus_test hr he (h.outer_small hr hk) d
    zero_le_one le_rfl (by rw [one_mul]; exact h.focus_flat hr d)

theorem SaddlePoint.focus_late (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hk : 5000000 ≤ c.k) (d : ArcSide)
    (hg : h.score < 944/1000) :
    2*h.centralTrack d .count .curv-948/1000*h.centralTrack d .count .mid ≤
      69/10^12*(1+focusDrift c z x^2) :=
  h.focus_test hr he (h.outer_small hr hk) d (by norm_num) (by norm_num)
    (h.focus_after hr hg d)

end Patterns.Weighted.AxisFlow
