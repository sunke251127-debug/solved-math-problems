import Patterns.ConvLeading
import Mathlib.Data.Real.Sqrt

/-! The adjacent determinant of a binomial square, evaluated exactly
when the input sequence is a sum of two powers. -/

noncomputable section
namespace Patterns.Conv
open Finset

def powers (A B x y : ℝ) (k : ℕ) : ℝ := A * x^k + B * y^k

def squareMass (a : ℕ → ℝ) := massProduct 0 0 a a

theorem square_powers (A B x y : ℝ) (k : ℕ) :
    squareMass (powers A B x y) k =
    A^2 * (2*x)^k + 2*A*B*(x+y)^k + B^2*(2*y)^k := by
  have h : A^2 * (2*x)^k + 2*A*B*(x+y)^k + B^2*(2*y)^k =
      A*A*(x+x)^k + A*B*(x+y)^k + B*A*(y+x)^k + B*B*(y+y)^k := by
    rw [two_mul x, two_mul y, add_comm y x]
    ring
  rw [h]
  simp only [squareMass, massProduct, Nat.add_zero, add_pow, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold powers
  ring

/-- In particular this remains valid with a negative coefficient,
a negative base, or both. -/
theorem turan_square_powers (A B x y : ℝ) (j : ℕ) :
    turan (squareMass (powers A B x y)) (j+1) =
    2*A*B*(x-y)^2 * (2*A*B*(4*x*y)^j +
      (A^2*(2*x)^j + B^2*(2*y)^j)*(x+y)^j) := by
  simp only [turan, Nat.add_sub_cancel, square_powers, pow_succ, mul_pow]
  rw [show (4:ℝ)^j = (2^j:ℝ)^2 by rw [← pow_mul, mul_comm j, pow_mul]; norm_num]
  ring

namespace TwoDown

/-- The characteristic roots are d and -h. -/
structure Roots where
  d : ℝ
  h : ℝ
  hp : 1 ≤ d-h
  hh : 0 < h
  hl : h < 1

namespace Roots

theorem exists_of_weight {p z : ℝ} (hp : 1 ≤ p) (hz : 0 < z) (hz1 : z ≤ 1) :
    ∃ r : Roots, r.d-r.h = p ∧ r.d*r.h = z := by
  let a := Real.sqrt (p^2 + 4*z)
  have he : a^2 = p^2 + 4*z := Real.sq_sqrt (by positivity)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have h1 : p < a := by nlinarith
  have h2 : a < p+2 := by nlinarith
  exact ⟨⟨(p+a)/2,(a-p)/2, by linarith, by linarith, by linarith⟩, by dsimp; ring,
    by dsimp; nlinarith⟩

variable (r : Roots)

theorem hd : 1 < r.d := by linarith [r.hp, r.hh]

theorem denom : 0 < r.d+r.h := add_pos (zero_lt_one.trans r.hd) r.hh

def H := (1+r.d)*(1-r.h)

theorem H_pos : 0 < r.H :=
  mul_pos (by linarith [r.hd]) (sub_pos.mpr r.hl)

def coeff : ℕ → ℝ :=
  powers ((1+r.d)/(r.d+r.h)) (-(1-r.h)/(r.d+r.h)) r.d (-r.h)

theorem mass_eq (m : Weighted.Model) (hp : m.p = r.d-r.h) (hz : m.z = r.d*r.h)
    (hb : m.boundary = 1) : Weighted.mass m = r.coeff := by
  funext k
  have h := r.denom.ne'
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [Weighted.mass, coeff, powers]
      field_simp
      ring
    | 1 =>
      rw [Weighted.mass, coeff, powers, hp, hb]
      field_simp
      ring
    | j+2 =>
      rw [Weighted.mass, ih (j+1) (by omega), ih j (by omega), hp, hz]
      simp only [coeff, powers, pow_succ]
      ring

def S (j : ℕ) : ℝ := (1+r.d)^2*r.d^j + (1-r.h)^2*(-r.h)^j

def diffTerm (j : ℕ) : ℝ := 2*r.H*(-2*r.d*r.h)^j - (r.d-r.h)^j*r.S j

theorem turan_formula (j : ℕ) :
    turan (squareMass r.coeff) (j+1) =
      (2^(j+1)*r.H/(r.d+r.h)^2)*r.diffTerm j := by
  rw [coeff, turan_square_powers, diffTerm, S, H, ← sub_eq_add_neg]
  have h := r.denom.ne'
  rw [show 4*r.d*(-r.h) = 2*(-2*r.d*r.h) by ring, mul_pow (2:ℝ) (-2*r.d*r.h),
    mul_pow (2:ℝ) r.d, mul_pow (2:ℝ) (-r.h), pow_succ]
  field_simp
  ring

end Roots
end TwoDown
end Patterns.Conv
