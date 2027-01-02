import Patterns.SlopeOrder

/-!
# The bounded error in the odd reference line

Write the scaled loss as the activity minus a remainder. The latter
is the product of two nonnegative decreasing functions of the reciprocal
activity, so its exact upper bound comes from the origin.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Switch

variable {x y t : ℝ}

def errorAt (l : ℕ) (x : ℝ) :=
  (rest x l).2 / odd x l * (1 + ((l:ℝ)+1)/odd x l)

def error (l : ℕ) (t : ℝ) := t - ((l:ℝ)+1)^2 * loss (2*l+1) t

theorem errorAt_nonneg (hx : 0 ≤ x) (l : ℕ) : 0 ≤ errorAt l x :=
  mul_nonneg (div_nonneg (rest_nonneg hx l).2 (odd_pos hx l).le)
    (add_nonneg zero_le_one (div_nonneg (by positivity) (odd_pos hx l).le))

theorem errorAt_anti (hx : 0 ≤ x) (h : x ≤ y) (l : ℕ) :
    errorAt l y ≤ errorAt l x := by
  have he := div_le_div_of_nonneg_left (by positivity : 0 ≤ (l:ℝ)+1)
    (odd_pos hx l) (odd_mono hx h l)
  exact mul_le_mul (rest_anti hx h l).2 (add_le_add le_rfl he)
    (add_nonneg zero_le_one (div_nonneg (by positivity) (odd_pos (hx.trans h) _).le))
    (div_nonneg (rest_nonneg hx _).2 (odd_pos hx _).le)

theorem errorAt_zero (l : ℕ) : errorAt l 0 = (l:ℝ)*(l+2)/3 := by
  rw [errorAt,at_zero,(rest_zero l).2,div_self (by positivity)]
  field_simp
  ring

theorem loss_value (ht : 0 < t) (l : ℕ) :
    loss (2*l+1) t = t / (odd (1/t) l)^2 := by
  rw [loss,(reverse_pair ht l).2,pow_succ,mul_pow,
    show t^(2*l) = (t^l)^2 by rw [← pow_mul,Nat.mul_comm]]
  exact mul_div_mul_left _ _ (by positivity)

theorem error_eq (ht : 0 < t) (l : ℕ) : error l t = errorAt l (1/t) := by
  have hh := odd_pos (by positivity : 0 ≤ 1/t) l
  have he : t * (odd (1/t) l - ((l:ℝ)+1)) = (rest (1/t) l).2 := by
    rw [odd,add_sub_cancel_left,← mul_assoc,mul_one_div,div_self ht.ne',one_mul]
  rw [error,loss_value ht,errorAt,← he]
  field_simp
  ring

theorem error_zero (l : ℕ) : error l 0 = 0 := by
  simp [error,loss]

theorem error_nonneg (ht : 0 ≤ t) (l : ℕ) : 0 ≤ error l t := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,error_zero]
  rw [error_eq h]
  exact errorAt_nonneg (by positivity) _

theorem error_mono (hx : 0 ≤ x) (h : x ≤ y) (l : ℕ) : error l x ≤ error l y := by
  rcases hx.eq_or_lt with he|he
  · rw [← he,error_zero]
    exact error_nonneg (hx.trans h) _
  rw [error_eq he,error_eq (he.trans_le h)]
  exact errorAt_anti (div_nonneg zero_le_one (hx.trans h)) (one_div_le_one_div_of_le he h) _

theorem error_le (ht : 0 ≤ t) (l : ℕ) : error l t ≤ (l:ℝ)*(l+2)/3 := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,error_zero]
    positivity
  rw [error_eq h,← errorAt_zero]
  exact errorAt_anti le_rfl (by positivity) _

end Patterns.Weighted.Slope
