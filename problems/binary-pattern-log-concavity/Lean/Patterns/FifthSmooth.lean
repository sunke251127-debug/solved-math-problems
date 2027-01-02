import Patterns.FifthSpeed
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions

/-!
# Regular functions at the pole

The divided difference of the rational main term is analytic
at t. The reciprocal of the normalized root has a right derivative
there, obtained directly from the constant correction.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Horner Filter Set Topology

variable {t z : ℝ}

private theorem powers_analytic (a b : ℝ) (n : ℕ) :
    AnalyticAt ℝ (fun y => powers a y n) b := by
  induction n with
  | zero => simp only [powers]; fun_prop
  | succ n ih => simp only [powers]; fun_prop

theorem main_analytic (ht : 0 < t) (he : septic t = 0) :
    AnalyticAt ℝ (mainTerm t) t := by
  have h (n : ℕ) : AnalyticAt ℝ (fun z => powers (t-34) (z-34) n) t :=
    (powers_analytic (t-34) (t-34) n).comp (f := fun z => z-34) (by fun_prop)
  have hq : AnalyticAt ℝ (quotient t) t := by
    unfold quotient
    dsimp only
    fun_prop
  have hd : AnalyticAt ℝ (scale t) t := by
    unfold scale
    fun_prop (disch := positivity)
  have hu : AnalyticAt ℝ (fun z : ℝ => 1/z) t := by fun_prop (disch := positivity)
  have hf : AnalyticAt ℝ (eval r21) (1/t) := by unfold eval; fun_prop
  exact (hf.comp hu).div hd (scale_pos ht he le_rfl).ne'

theorem main_slope (ht : 0 < t) (he : septic t = 0) :
    DifferentiableAt ℝ (dslope (mainTerm t) t) t := by
  obtain ⟨p,hp⟩ := main_analytic ht he
  have ha : AnalyticAt ℝ (dslope (mainTerm t) t) t :=
    ⟨_,hp.has_fpower_series_dslope_fslope⟩
  exact ha.differentiableAt

def rho (t z : ℝ) := if z = t then 1/speed t else 1/(X z*(z-t))

theorem rho_diff (ht : 0 < t) (he : septic t = 0) :
    HasDerivWithinAt (rho t) (-offset t / (speed t * speed t)) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ioi t \ {t} = Ioi t by
      ext y
      simp only [mem_Ioi]
      exact and_iff_left_of_imp fun hy => hy.ne']
  have hp := speed_pos ht he
  have hs := (X_speed ht he).mul_const (speed t)
  apply ((X_offset ht he).neg.div hs (by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : t < z := hz
  have hx := (X_spec ht he hz').1
  have hd := sub_pos.mpr hz'
  rw [slope_def_field]
  simp only [Pi.div_apply,rho,if_pos,if_neg hz'.ne']
  field_simp
  ring

theorem sum_diff {f g : ℝ → ℝ} (s : List Horner.Row)
    (hf : DifferentiableWithinAt ℝ f (Ioi t) t)
    (hg : DifferentiableWithinAt ℝ g (Ioi t) t) :
    DifferentiableWithinAt ℝ (fun z => sum s (f z) (g z)) (Ioi t) t := by
  induction s with
  | nil => exact differentiableWithinAt_const _
  | cons a s ih =>
    have ha : Differentiable ℝ (eval a) := by unfold eval; fun_prop
    exact ((ha _).comp_differentiableWithinAt t hg).add (hf.mul ih)

end Patterns.Weighted.Fifth.Steps
