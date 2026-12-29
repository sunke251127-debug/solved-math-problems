import Patterns.AxisFlowLoadedContact

/-!
# A bound on the comparison polynomials at both parities

Two consecutive steps multiply the denominator by at
least one plus the argument. The even case will be
used to estimate the possible boundary term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem compact_pol (hx : 0 ≤ x) (j : ℕ) :
    (1+x)*pol x j ≤ pol x (j+2) := by
  have h : pol x j ≤ pol x (j+1) := by
    cases j with
    | zero => simp [pol]
    | succ i =>
      rw [pol]
      exact le_add_of_nonneg_right (mul_nonneg hx (pol_pos hx i).le)
  rw [pol,add_mul,one_mul]
  exact add_le_add h le_rfl

theorem compact_decay (hx : 0 ≤ x) (hw : 0 < w)
    (h₀ : x ≤ 10^7*w^2) (h₁ : x ≤ w^2*(1+x)) (j : ℕ) :
    x^j ≤ 10^7*(w^j)^2 * (pol x j)^2 := by
  induction j using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => norm_num [pol]
    | 1 => simpa [pol] using h₀
    | j+2 =>
      rw [pow_add x j 2,pow_add w j 2]
      have he := mul_le_mul (ih j (by omega)) (pow_le_pow_left₀ hx h₁ 2)
        (sq_nonneg _) (by positivity)
      have ht := pow_le_pow_left₀ (mul_nonneg (by positivity) (pol_pos hx j).le)
        (compact_pol hx j) 2
      linarith only [he,mul_le_mul_of_nonneg_left ht
        (show 0 ≤ 10^7*(w^j*w^2)^2 by positivity)]

end Patterns.Weighted.AxisFlow
