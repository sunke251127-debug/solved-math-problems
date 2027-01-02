import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A polynomial in the activity and the reciprocal length

The inner variable is the activity z. The outer variable u will be
1/n at a positive length n. Division by u after subtracting the
constant term is exact, including at u = 0 by polynomial extension.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Filter Topology

abbrev Form := Polynomial (Polynomial ℚ)

def atPair (z u : ℝ) : Form →+* ℝ :=
  eval₂RingHom (aeval z : ℚ[X] →ₐ[ℚ] ℝ).toRingHom u

@[simp] theorem pair_C (z u : ℝ) (f : ℚ[X]) : atPair z u (C f) = aeval z f :=
  eval₂_C (aeval z : ℚ[X] →ₐ[ℚ] ℝ).toRingHom u

@[simp] theorem pair_X (z u : ℝ) : atPair z u X = u := eval₂_X (aeval z : ℚ[X] →ₐ[ℚ] ℝ).toRingHom u

theorem continuous_pair (p : Form) : Continuous (fun x : ℝ × ℝ => atPair x.1 x.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n f =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, pair_C, pair_X]
    exact (f.continuous_aeval.comp continuous_fst).mul (continuous_snd.pow _)

theorem split (p : Form) (z u : ℝ) :
    atPair z u p = aeval z (p.coeff 0) + u * atPair z u (divX p) := by
  have h := congrArg (atPair z u) (X_mul_divX_add p)
  rw [map_add,map_mul,pair_X,pair_C,add_comm] at h
  exact h.symm

@[simp] theorem pair_zero (p : Form) (z : ℝ) :
    atPair z 0 p = aeval z (p.coeff 0) := by
  rw [split, zero_mul, add_zero]

/-- The difference quotient at u = 0 of a rational function in u,z. -/
structure Fraction where
  top : Form
  bot : Form

namespace Fraction

def val (f : Fraction) (z u : ℝ) : ℝ := atPair z u f.top / atPair z u f.bot

def step (f : Fraction) : Fraction :=
  ⟨divX f.top * C (f.bot.coeff 0) - C (f.top.coeff 0)*divX f.bot,
    f.bot * C (f.bot.coeff 0)⟩

variable (f : Fraction) {z u : ℝ}

theorem continuousAt (h : atPair z u f.bot ≠ 0) :
    ContinuousAt (fun x : ℝ × ℝ => f.val x.1 x.2) (z,u) :=
  (continuous_pair f.top).continuousAt.div (continuous_pair f.bot).continuousAt h

theorem step_nonzero (h : atPair z 0 f.bot ≠ 0) : atPair z 0 f.step.bot ≠ 0 := by
  simp only [pair_zero] at h
  change atPair z 0 (f.bot * C (f.bot.coeff 0)) ≠ 0
  rw [map_mul,pair_C,pair_zero]
  exact mul_ne_zero h h

theorem sub (h₀ : atPair z 0 f.bot ≠ 0) (h : atPair z u f.bot ≠ 0) :
    f.val z u - f.val z 0 = u * f.step.val z u := by
  rw [pair_zero] at h₀
  simp only [val, step, map_sub, map_mul, pair_C, pair_zero]
  field_simp
  rw [split f.top z u, split f.bot z u]
  ring

end Fraction
end Patterns.Weighted.Joint
