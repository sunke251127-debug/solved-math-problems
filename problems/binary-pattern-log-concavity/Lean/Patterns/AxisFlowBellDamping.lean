import Patterns.AxisFlowBellRoot

/-!
# Gaussian damping of one step

A small phase displacement makes the cubic
term less than a tenth of the variance cost.
Use the same upper bound for the true step
and the exponential model.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

theorem bell_damp (hx : 0 ≤ x) (hl : x ≤ 1/100) (hv : 0 ≤ v)
    (hh : v ≤ 3*x^2) (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ 8*x*v) :
    ‖A‖ ≤ Real.exp (-(2/5)*v) ∧
    ‖(Real.exp (-(v/2)):ℂ)‖ ≤ Real.exp (-(2/5)*v) ∧
    ‖A-(Real.exp (-(v/2)):ℂ)‖ ≤ 9*x*v := by
  have ht : v ≤ 3*x := by
    linarith only [hh,mul_le_mul_of_nonneg_right hl hx,hx]
  refine ⟨?_,?_,?_⟩
  · have he : A = (A-1+↑(v/2:ℝ))+(↑(1-v/2:ℝ):ℂ) := by
      push_cast
      ring
    have hn := norm_add_le (A-1+↑(v/2:ℝ)) (↑(1-v/2:ℝ):ℂ)
    rw [← he,Complex.norm_of_nonneg (by linarith only [ht,hl] : 0 ≤ 1-v/2)] at hn
    linarith only [hn,ha,hv,mul_le_mul_of_nonneg_right hl hv,Real.add_one_le_exp (-(2/5)*v)]
  · rw [Complex.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    linarith only [hv]
  have hn := norm_sub_le (A-1+↑(v/2:ℝ)) ((Real.exp (-(v/2)):ℂ)-1+↑(v/2:ℝ))
  rw [show A-1+↑(v/2:ℝ)-((Real.exp (-(v/2)):ℂ)-1+↑(v/2:ℝ)) =
    A-(Real.exp (-(v/2)):ℂ) by ring] at hn
  linarith only [hn,ha,bell_exp hv,mul_le_mul_of_nonneg_right ht hv,mul_nonneg hx hv]

theorem bell_telescope (hx : 0 ≤ x) (ha : ‖A‖ ≤ x) (hb : ‖B‖ ≤ x)
    (hv : ‖A-B‖ ≤ v) (n : ℕ) :
    ‖A^(n+1)-B^(n+1)‖ ≤ ((n:ℝ)+1)*v*x^n := by
  have hp := (norm_nonneg _).trans hv
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [show A^(n+1+1)-B^(n+1+1) =
        (A^(n+1)-B^(n+1))*A+B^(n+1)*(A-B) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ]
    apply (add_le_add (mul_le_mul ih ha (norm_nonneg _) (by positivity))
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb _) hv (norm_nonneg _)
        (by positivity))).trans_eq
    ring

end Patterns.Weighted.AxisFlow
