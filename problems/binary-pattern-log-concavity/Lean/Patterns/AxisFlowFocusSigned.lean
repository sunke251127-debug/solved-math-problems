import Patterns.AxisFlowFocusRead

/-!
# A signed test involving only the true counts

The sign test is now a single integral of a
continuous real function. It uses no marked
terms and no divisions by the middle reading.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def SaddlePoint.focus (h : SaddlePoint c z x) (d : ArcSide) (q u : ℝ) :=
  2*h.track d .curv .count u-q*h.track d .mid .count u

theorem SaddlePoint.focus_identity (h : SaddlePoint c z x) (hk : 2 ≤ c.k)
    (d : ArcSide) (q : ℝ) :
    (∫ u in (0:ℝ)..10, h.focus d q u)/π =
      2*h.centralTrack d .count .curv-q*h.centralTrack d .count .mid := by
  have hc := ((h.track_continuous hk d .curv .count).intervalIntegrable (μ:=volume) 0 10).const_mul 2
  have hm := ((h.track_continuous hk d .mid .count).intervalIntegrable (μ:=volume) 0 10).const_mul q
  simp only [focus,centralTrack]
  rw [intervalIntegral.integral_sub hc hm,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem SaddlePoint.focus_signed (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hk : 5000000 ≤ c.k) (d : ArcSide) :
    (∫ u in (0:ℝ)..10, h.focus d 1 u) ≤
      69/10^12*(1+Density.profile c.p x z)*π := by
  rw [← div_le_iff₀ Real.pi_pos,h.focus_identity (by omega : 2 ≤ c.k),one_mul,
    ← h.drift_profile]
  exact h.focus_large hr he hk d

theorem SaddlePoint.focus_signed_late (h : SaddlePoint c z x) (hr : h.range)
    (he : 1/4 ≤ Density.share c.p x z) (hk : 5000000 ≤ c.k) (d : ArcSide)
    (hg : h.score < 944/1000) :
    (∫ u in (0:ℝ)..10, h.focus d (948/1000) u) ≤
      69/10^12*(1+Density.profile c.p x z)*π := by
  rw [← div_le_iff₀ Real.pi_pos,h.focus_identity (by omega : 2 ≤ c.k),← h.drift_profile]
  exact h.focus_late hr he hk d hg

end Patterns.Weighted.AxisFlow
