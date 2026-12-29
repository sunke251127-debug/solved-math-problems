import Patterns.AxisFlowBellOther

/-!
# The main root to second order

The second moment in the quadratic equation
survives division by the distance to the other
root. The remaining error has an extra factor
of the width times the angle.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem SaddlePoint.bell_root (h : SaddlePoint c z x) (hr : h.range)
    (ht : 0 ≤ t) (hl : (c.p:ℝ)*t ≤ 1) (hu : |waveSD c z x*t| ≤ 10)
    (hh : PhasePair c.p x (Density.share c.p x z) t A B) :
    let v := (waveSD c z x*t)^2/(slotsAt c:ℝ)
    ‖A-1+↑(v/2:ℝ)‖ ≤ 8*((c.p:ℝ)*t)*v := by
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hm := h.bell_average hr ht hl
  dsimp only at hm ⊢
  rw [hh.lin,hh.const,h.standard] at hm
  exact bell_remove (by positivity) (by positivity) (wave_ratio_range he hf).2.le
    (h.central_pair hr.2.1 hu hh).2.1 (h.bell_other hr ht hl hu hh) hm

theorem bell_exp (hv : 0 ≤ v) :
    ‖(Real.exp (-(v/2)):ℂ)-1+↑(v/2:ℝ)‖ ≤ v^2/8 := by
  have hq : (↑(-(v/2)):ℂ).re ≤ 0 := by rw [Complex.ofReal_re]; linarith only [hv]
  have hh := phase_rest_bound (X:=(↑(-(v/2)):ℂ)) hq 2
  rw [show (Real.exp (-(v/2)):ℂ)-1+↑(v/2:ℝ) = phaseRest (↑(-(v/2)):ℂ) 2 by
    simp [phaseRest,Complex.ofReal_exp]]
  apply hh.trans_eq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
  norm_num [Nat.factorial] <;> ring

end Patterns.Weighted.AxisFlow
