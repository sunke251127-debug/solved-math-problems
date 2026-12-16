import Patterns.ConvPower
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Polynomial.Coeff

/-! Finite-order ultra-log-concavity certificates for real polynomials.
The order can exceed the degree. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

def Good (n : ℕ) (p : ℝ[X]) := Powers 1 1 0 n p.coeff

variable {a b : ℕ} {p q : ℝ[X]}

theorem Good.mul (hp : Good a p) (hq : Good b q) : Good (a+b) (p*q) := by
  have hh := Powers.convolve hp hq zero_le_one le_rfl zero_le_one le_rfl
  rw [zero_add,← Nat.cast_add] at hh
  have he : (p*q).coeff = convolve p.coeff q.coeff := by
    funext i
    rw [coeff_mul,convolve]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => p.coeff j*q.coeff k) i
  rw [Good,he]
  exact hh

theorem Good.one (a : ℕ) : Good a 1 := by
  refine ⟨le_rfl,?_,?_,?_,?_⟩
  · intro i
    simp only [coeff_one]
    split <;> norm_num
  · intro i j k hij hjk _ hk
    simp only [coeff_one] at hk ⊢
    split_ifs at * <;> first | norm_num at *; done | omega
  · intro i hi
    simp only [coeff_one] at hi
    split at hi
    · subst i; simp
    · exact (lt_irrefl _ hi).elim
  · intro i _ h
    simp [coeff_one] at h

theorem Good.raise (hp : Good a p) (h : a ≤ b) : Good b p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hp.mul (Good.one k)

theorem Good.pow (hp : Good a p) (k : ℕ) : Good (k*a) (p^k) := by
  induction k with
  | zero => simpa using Good.one 0
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hp

def linear (u v : ℝ) := C u+C v*X

def quadratic (u v w : ℝ) := linear u v+C w*X^2

theorem linear_coeff (u v : ℝ) (n : ℕ) :
    (linear u v).coeff n=if n=0 then u else if n=1 then v else 0 := by
  simp only [linear,coeff_add,coeff_C,coeff_C_mul,coeff_X]
  split_ifs <;> first | omega | simp

theorem quadratic_coeff (u v w : ℝ) (n : ℕ) :
    (quadratic u v w).coeff n=if n=0 then u else if n=1 then v else if n=2 then w else 0 := by
  simp only [quadratic,coeff_add,linear_coeff,coeff_C_mul,coeff_X_pow]
  split_ifs <;> first | omega | simp

theorem Good.linear {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    Good 1 (Four.linear u v) := by
  have hlt (i : ℕ) (hi : 0 < (Four.linear u v).coeff i) : i ≤ 1 := by
    rw [linear_coeff] at hi
    split_ifs at hi <;> first | omega | exact (lt_irrefl _ hi).elim
  refine ⟨le_rfl,?_,?_,?_,?_⟩
  · intro i
    rw [linear_coeff]; split_ifs <;> positivity
  · intro i j k _ hjk _ hk
    have := hlt k hk
    have he : j=0 ∨ j=k := by omega
    rcases he with rfl|rfl
    · simpa [linear_coeff] using hu
    · exact hk
  · intro i hi
    exact_mod_cast hlt i hi
  · intro i _ h
    have := hlt _ h
    obtain rfl : i=0 := by omega
    norm_num [linear_coeff]

theorem Good.quadratic {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : 3*u*w ≤ v^2) : Good 3 (Four.quadratic u v w) := by
  have hp (i : ℕ) : 0 < (Four.quadratic u v w).coeff i ↔ i ≤ 2 := by
    rw [quadratic_coeff]
    by_cases h : i ≤ 2
    · interval_cases i <;> norm_num [hu,hv,hw]
    · simp [h,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  refine ⟨le_rfl,?_,?_,?_,?_⟩
  · intro i
    rw [quadratic_coeff]; split_ifs <;> positivity
  · intro i j k _ hjk _ hk
    exact (hp _).mpr (hjk.trans ((hp _).mp hk))
  · intro i hi
    exact_mod_cast ((hp i).mp hi).trans (by decide : 2 ≤ 3)
  · intro i _ hi
    have := (hp _).mp hi
    have h : i ≤ 1 := by omega
    interval_cases i <;> norm_num [quadratic_coeff]
    · linarith
    · positivity

theorem Good.binomial (n : ℕ) : Good n ((1+X)^n) := by
  have h := (Good.linear (show (0:ℝ)<1 by norm_num) zero_le_one).pow n
  simpa [Four.linear] using h

end Patterns.Four
