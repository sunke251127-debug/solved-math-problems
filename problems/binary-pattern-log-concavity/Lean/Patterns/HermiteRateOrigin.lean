import Patterns.HermiteSharp

/-!
# First coefficients of the two three-step profiles

The sign of the determinant at zero determines the possible
positive loss. We number the singular indices by r starting at
zero. Dividing the middle polynomial by X retains a positive
constant term and a strictly positive quadratic coefficient.
-/

noncomputable section
namespace Patterns.Weighted.HermiteRate
open Hermite Polynomial

def middle (e : Bool) (m : ℕ) : ℝ[X] := if e then B m else E m

def index (e : Bool) (r : ℕ) : ℕ := if e then 2*r+4 else 2*r+3

def linear (e : Bool) (r : ℕ) : ℝ :=
  if e then unitMass (r+1) + 2 * unitMass (r+2) else unitMass (r+1)

def deficit (r : ℕ) := unitMass r * unitMass (r+3)

theorem origin (p : ℝ[X]) : p.eval 0 = p.coeff 0 := by
  have h := congrArg (fun f : ℝ[X] => f.eval 0) (X_mul_divX_add p)
  simpa only [eval_add,eval_mul,eval_X,zero_mul,zero_add,eval_C] using h.symm

theorem middle_eval (e : Bool) (m : ℕ) (a : ℝ) :
    (middle e m).eval a = value e a m := by
  cases e <;> rfl

theorem index_ge (e : Bool) (r : ℕ) : 3 ≤ index e r := by
  unfold index
  split <;> omega

theorem linear_pos (e : Bool) (r : ℕ) : 0 < linear e r := by
  cases e
  · exact unit_pos (r+1)
  exact add_pos (unit_pos (r+1)) (mul_pos (by norm_num) (unit_pos (r+2)))

theorem deficit_pos (r : ℕ) : 0 < deficit r := mul_pos (unit_pos r) (unit_pos (r+3))

theorem middle_succ (m : ℕ) : middle true (m+1) = E m + X * (C 2 * E (m+1)) := by
  rw [middle,if_pos rfl,B,deriv_E]

theorem middle_coeff (e : Bool) (m i : ℕ) : 0 ≤ (middle e m).coeff i := by
  cases e
  · exact coeff_nonneg m i
  rw [middle,if_pos rfl,B,coeff_add,coeff_derivative]
  refine add_nonneg (mul_nonneg (coeff_nonneg _ _) (by positivity)) ?_
  cases i with
  | zero => simp only [coeff_X_mul_zero,le_refl]
  | succ i =>
    rw [coeff_X_mul,coeff_C_mul]
    exact mul_nonneg (by norm_num) (coeff_nonneg _ _)

theorem singular_plain (r : ℕ) :
    (E (2*r+3)).coeff 0 = 0 ∧ (E (2*r+3)).coeff 1 = unitMass (r+1) ∧
      0 < (E (2*r+3)).coeff 3 := by
  constructor
  · rw [Hermite.coeff_zero,show 2*r+3=2*(r+1)+1 by omega,half_odd]
  constructor
  · rw [coeff_E,if_pos (by omega),show 2*r+3-1=2*(r+1) by omega,half_even]
    simp [unitMass]
  rw [coeff_E,if_pos (by omega),show 2*r+3-3=2*r by omega,half_even]
  exact div_pos (unit_pos r) (by norm_num [Nat.factorial])

theorem singular (e : Bool) (r : ℕ) :
    (middle e (index e r)).coeff 0 = 0 ∧
    (middle e (index e r)).coeff 1 = linear e r ∧
    0 < (middle e (index e r)).coeff 3 := by
  cases e
  · exact singular_plain r
  change (middle true (2*r+3+1)).coeff 0 = 0 ∧
    (middle true (2*r+3+1)).coeff 1 = _ ∧ 0 < (middle true (2*r+3+1)).coeff 3
  rw [middle_succ]
  obtain ⟨hz,hl,ht⟩ := singular_plain r
  refine ⟨by rw [coeff_add,hz,coeff_X_mul_zero,add_zero],?_,?_⟩
  · change _ = unitMass (r+1) + 2*(1/((r+2).factorial:ℝ))
    rw [coeff_add,hl,coeff_X_mul,coeff_C_mul,Hermite.coeff_zero,
      show 2*r+3+1=2*(r+2) by omega,half_even]
  rw [coeff_add,coeff_X_mul,coeff_C_mul]
  exact add_pos_of_pos_of_nonneg ht (mul_nonneg (by norm_num) (coeff_nonneg _ _))

end Patterns.Weighted.HermiteRate
