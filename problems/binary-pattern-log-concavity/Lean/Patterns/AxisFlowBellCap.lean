import Patterns.AxisFlowBellCost

/-!
# An explicit restriction on the pressure profile

Combine the signed Gaussian integral and the
one-sided test on the true neighbors. No
integral or approximation error remains in the
conclusion.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_cap (he : 1/4 ≤ e) (hf : e < 1) (hq : 0 ≤ q) (hl : q ≤ 1)
    (hd : 0 ≤ g) (hf' : Continuous f)
    (hh : ∀ u, 0 ≤ u → u ≤ 10 →
      |f u-bellTarget q g e u| ≤ (1+g)/400000*bellMajor u+3/10^16)
    (hi : (∫ u in (0:ℝ)..10, f u) ≤ 69/10^12*(1+g)*π) :
    g < q+73/10000 := by
  rcases le_total g q with ha|ha
  · linarith only [ha]
  have ht := bell_target_lower he hf hq ha
  have hb := bell_difference hf' (bell_target_continuous q g e) (by positivity) hh
  have hp := mul_le_mul_of_nonneg_left Real.pi_lt_four.le
    (by positivity : 0 ≤ 69/10^12*(1+g))
  linarith only [ht,hb,hi,hp,hl]

theorem SaddlePoint.bell_test (h : SaddlePoint c z x) (hr : h.range)
    (hn : 400000*(c.p:ℝ) ≤ waveSD c z x) (he : 1/4 ≤ Density.share c.p x z)
    (ho : OuterSmall c.k (waveCut x (outerAngle c.p)))
    (hq : 0 ≤ q) (hl : q ≤ 1) (hg : h.score ≤ q*scale 1 c.k) :
    Density.profile c.p x z < q+73/10000 := by
  have hk := hr.2.1
  have hd : 0 ≤ Density.profile c.p x z := by rw [← h.drift_profile]; positivity
  have hf := (Density.share_bounds (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight).2
  apply bell_cap he hf hq hl hd (h.focus_continuous (by omega) .before q)
    (fun _ hu hw => h.bell_point hr hn he hq hl hu hw .before)
  rw [← div_le_iff₀ Real.pi_pos,h.focus_identity (by omega : 2 ≤ c.k),← h.drift_profile]
  exact h.focus_test hr he ho .before hq hl (h.focus_cap hr hq hl hg .before)

theorem SaddlePoint.bell_large (h : SaddlePoint c z x) (hr : h.range)
    (hk : 1000000000000000000 ≤ c.k) (he : 1/4 ≤ Density.share c.p x z)
    (hq : 0 ≤ q) (hl : q ≤ 1) (hg : h.score ≤ q*scale 1 c.k) :
    Density.profile c.p x z < q+73/10000 :=
  h.bell_test hr (h.bell_threshold hr hk) he (h.outer_small hr (by omega)) hq hl hg

end Patterns.Weighted.AxisFlow
