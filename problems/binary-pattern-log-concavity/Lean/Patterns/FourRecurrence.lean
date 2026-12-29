import Patterns.FourRoots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Continuants in the shifted variable. At the exceptional left end
the first polynomial is t−1 and the adjacent edge has weight 1. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open scoped ComplexConjugate

/-- The default upper bound retains the unit-activity law.
The root and Newton arguments work with any upper bound. -/
structure Law (Z : ℝ := 1) where
  e : Bool
  z : ℝ
  hz : 0 ≤ z
  hz' : z ≤ Z

namespace Law
variable {Z : ℝ} (w : Law Z)

/-- For r ≥ 1 the cost polynomial is x^(r−e) P_r(1+x). -/
def P : ℕ → ℂ[X]
  | 0 => if w.e then X-1 else 1
  | 1 => X*P 0+C (w.e.toNat:ℂ)
  | r+2 => X*P (r+1)+C (w.z:ℂ)*P r

def depth (r : ℕ) := r+w.e.toNat

theorem real_poly (r : ℕ) : (w.P r).map (starRingEnd ℂ)=w.P r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => cases h : w.e <;> simp [P,h]
    | 1 => rw [P,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,ih 0 (by omega)]; simp
    | j+2 =>
      rw [P,Polynomial.map_add,Polynomial.map_mul,map_X,Polynomial.map_mul,map_C,ih (j+1) (by omega),ih j (by omega)]
      simp

private theorem product_re (x u v : ℂ) (a : ℝ) :
    ((x*u+a*v)*conj u).re=x.re*(u.re^2+u.im^2)+a*(u*conj v).re := by
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem neg_re {x : ℂ} (hx : x.re < 0) (j : ℕ) :
    (eval x (w.P (j+1))*conj (eval x (w.P j))).re < 0 := by
  induction j with
  | zero =>
    change (eval x (w.P 1)*conj (eval x (w.P 0))).re < 0
    rw [show w.P 1=X*w.P 0+C (w.e.toNat:ℂ) by simp only [P],eval_add,eval_mul,eval_X,eval_C]
    cases h : w.e
    · simpa [P,h] using hx
    · simp only [P,h,ite_true,eval_sub,eval_X,eval_one,Bool.toNat_true,
        Nat.cast_one]
      have hh := product_re x (x-1) 1 1
      simp at hh ⊢
      rw [hh]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx.le
        (add_nonneg (sq_nonneg (x.re-1)) (sq_nonneg x.im))]
  | succ j ih =>
    have hu : eval x (w.P (j+1)) ≠ 0 := by intro h; simp [h] at ih
    have hp : 0 < (eval x (w.P (j+1))).re^2+(eval x (w.P (j+1))).im^2 := by
      by_contra! he
      apply hu
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (eval x (w.P (j+1))).re,
        sq_nonneg (eval x (w.P (j+1))).im]
    rw [P,eval_add,eval_mul,eval_X,eval_mul,eval_C,product_re]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hx hp)
      (mul_nonpos_of_nonneg_of_nonpos w.hz ih.le)

theorem roots_right (r : ℕ) (z : ℂ) (hz : z ∈ (w.P r).roots) : 0 ≤ z.re := by
  have he : eval z (w.P r)=0 := (Polynomial.mem_roots (Polynomial.ne_zero_of_mem_roots hz)).mp hz
  by_contra! h
  have hh := w.neg_re h r
  simp [he] at hh

end Law

end Patterns.Four
