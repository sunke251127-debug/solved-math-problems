import Patterns.TurningRegular

/-!
# Rational expressions in the weight and the reciprocal length

In the point (z,u), u will be 1/n. The next length n+1 corresponds
to nextInv u. The same argument covers evaluation at u=0.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Polynomial Filter Topology

variable {t : ℝ} {v : Point → ℝ}

def nextInv (u : ℝ) : ℝ := u / (1+u)

theorem next_zero : nextInv 0 = 0 := by simp [nextInv]

theorem regular_next : Regular t (fun x => nextInv x.2) :=
  Regular.snd.div ((Regular.const 1).add Regular.snd) (by simp [origin])

theorem regular_single (p : ℚ[X]) :
    Regular t (fun x => aeval x.1 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n f =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact (Regular.const _).mul (Regular.fst.pow n)

theorem regular_form (h : Regular t v) (p : Form) :
    Regular t (fun x => atPair x.1 (v x) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n f =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul,map_pow,pair_C,pair_X]
    exact (regular_single f).mul (h.pow n)

theorem regular_val (h : Regular t v) (hv : v (origin t) = 0)
    (f : Fraction) (hf : atPair t 0 f.bot ≠ 0) :
    Regular t (fun x => f.val x.1 (v x)) :=
  (regular_form h f.top).div (regular_form h f.bot) (by rw [hv]; exact hf)

theorem regular_zero (f : Fraction) (hf : atPair t 0 f.bot ≠ 0) :
    Regular t (fun x => f.val x.1 0) :=
  regular_val (Regular.const 0) rfl f hf

theorem regular_plain (f : Fraction) (hf : atPair t 0 f.bot ≠ 0) :
    Regular t (fun x => f.val x.1 x.2) :=
  regular_val Regular.snd rfl f hf

theorem regular_shift (f : Fraction) (hf : atPair t 0 f.bot ≠ 0) :
    Regular t (fun x => f.val x.1 (nextInv x.2)) :=
  regular_val regular_next next_zero f hf

theorem step_local (h : Regular t v) (hv : v (origin t) = 0)
    (f : Fraction) (hf : atPair t 0 f.bot ≠ 0) :
    ∀ᶠ x in 𝓝 (origin t), f.val x.1 (v x) - f.val x.1 0 = v x * f.step.val x.1 (v x) := by
  have h₁ := (regular_form (t:=t) (Regular.const 0) f.bot).continuous.eventually_ne hf
  have h₂ := (regular_form h f.bot).continuous.eventually_ne (by rw [hv]; exact hf)
  filter_upwards [h₁,h₂] with x h₁ h₂
  exact f.sub h₁ h₂

end Patterns.Weighted.Turning
