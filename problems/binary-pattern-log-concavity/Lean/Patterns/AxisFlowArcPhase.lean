import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Orthogonality on one circle

The phase removes the requested integer length.
All other powers have integral zero, even when the
difference of exponents is negative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Complex

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

open scoped Real

def arcPoint (x t : ℝ) : ℂ := x * exp (I*t)

def arcPhase (n : ℕ) (t : ℝ) : ℂ := exp (-((n:ℂ)*I*t))

def arcScan (x : ℝ) (n : ℕ) (F : ℂ → ℂ) : ℂ :=
  (∫ t in -π..π, F (arcPoint x t)*arcPhase n t) / ((2:ℂ)*π)

theorem arc_norm (hx : 0 ≤ x) (t : ℝ) : ‖arcPoint x t‖ = x := by
  simp [arcPoint,norm_mul,Complex.norm_exp,abs_of_nonneg hx]

theorem phase_norm (n : ℕ) (t : ℝ) : ‖arcPhase n t‖ = 1 := by
  simp [arcPhase,Complex.norm_exp]

theorem wave_cancel (h : j ≠ n) :
    (∫ t in -π..π, exp (((j:ℂ)-n)*I*t)) = 0 := by
  have hd : (j:ℂ) ≠ n := by exact_mod_cast h
  have hc := mul_ne_zero (sub_ne_zero.mpr hd) I_ne_zero
  have he : exp (((j:ℂ)-n)*(2*π*I)) = 1 := by
    rw [sub_mul,Complex.exp_sub,exp_nat_mul_two_pi_mul_I,exp_nat_mul_two_pi_mul_I,div_one]
  rw [integral_exp_mul_complex hc,Complex.ofReal_neg,
    show ((j:ℂ)-n)*I*π = ((j:ℂ)-n)*I*(-(π:ℂ))+((j:ℂ)-n)*(2*π*I) by ring,
    Complex.exp_add,he,mul_one,sub_self,zero_div]

theorem arc_wave (x u : ℝ) (n j : ℕ) :
    (∫ t in -π..π, (u:ℂ)*arcPoint x t^j*arcPhase n t) =
      if j=n then (u:ℂ)*(x:ℂ)^j*((2:ℂ)*π) else 0 := by
  have he (t : ℝ) :
      (u:ℂ)*arcPoint x t^j*arcPhase n t =
        ((u:ℂ)*(x:ℂ)^j)*exp (((j:ℂ)-n)*I*t) := by
    rw [arcPoint,arcPhase,mul_pow,← Complex.exp_nat_mul,← mul_assoc (u:ℂ) ((x:ℂ)^j),
      mul_assoc (_ * _),← Complex.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  split
  · rename_i h
    subst j
    simp only [sub_self,zero_mul,Complex.exp_zero,intervalIntegral.integral_const,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_neg]
    ring
  rename_i h
  rw [wave_cancel h,mul_zero]

end Patterns.Weighted.AxisFlow
