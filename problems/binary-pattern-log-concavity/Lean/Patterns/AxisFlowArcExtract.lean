import Patterns.AxisFlowArcPhase

/-!
# Reading one coefficient on a circle

Absolute convergence at the positive real radius
dominates the entire circle. Integrate the series
against the length phase term by term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

open scoped Real

def ArcSeries (f : ℕ → ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ X : ℂ, 0 < ‖X‖ → ‖X‖ < 1 → HasSum (fun j : ℕ => (f j:ℂ)*X^j) (F X)

theorem ArcSeries.scan_sum (h : ArcSeries f F) (hx : 0 < x) (hu : x < 1) (n : ℕ) :
    HasSum (fun j : ℕ => ∫ t in -π..π, (f j:ℂ)*arcPoint x t^j*arcPhase n t)
      (∫ t in -π..π, F (arcPoint x t)*arcPhase n t) := by
  have he : ‖(x:ℂ)‖ = x := by simp [abs_of_pos hx]
  have hs := (h (x:ℂ) (by rwa [he]) (by rwa [he])).summable.norm
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F:=fun j t => (f j:ℂ)*arcPoint x t^j*arcPhase n t)
    (f:=fun t => F (arcPoint x t)*arcPhase n t)
    (fun j _ => ‖(f j:ℂ)*(x:ℂ)^j‖) ?_ ?_ ?_ ?_ ?_
  · intro j
    apply Continuous.aestronglyMeasurable
    unfold arcPoint arcPhase
    fun_prop
  · intro j
    apply Eventually.of_forall
    intro t _
    simp only [norm_mul,norm_pow,he,arc_norm hx.le,phase_norm,mul_one,le_refl]
  · exact Eventually.of_forall fun _ _ => hs
  · exact intervalIntegrable_const
  apply Eventually.of_forall
  intro t _
  exact (h (arcPoint x t) (by rwa [arc_norm hx.le]) (by rwa [arc_norm hx.le])).mul_right _

theorem ArcSeries.scan (h : ArcSeries f F) (hx : 0 < x) (hu : x < 1) (n : ℕ) :
    arcScan x n F = (f n:ℂ)*(x:ℂ)^n := by
  have hs := h.scan_sum hx hu n
  have ht : (∫ t in -π..π, F (arcPoint x t)*arcPhase n t) =
      (f n:ℂ)*(x:ℂ)^n*((2:ℂ)*π) := by
    rw [← hs.tsum_eq,tsum_eq_single n]
    · rw [arc_wave,if_pos rfl]
    intro j hj
    rw [arc_wave,if_neg hj]
  have hn : (2:ℂ)*π ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [arcScan,ht,mul_div_cancel_right₀ _ hn]

end Patterns.Weighted.AxisFlow
