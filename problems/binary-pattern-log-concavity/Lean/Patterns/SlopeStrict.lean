import Patterns.SlopeOptimal

/-!
# Strictness up to the limiting slope

When the odd score exceeds one the correction is strictly increasing.
This rules out even a single finite tangency to its asymptote.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Ray Low

variable {x y : ℝ} {P K l : ℕ}

theorem rest_pos (hx : 0 ≤ x) (hl : 0 < l) : 0 < (rest x l).2 := by
  obtain _|n := l
  · omega
  rw [right_step,left_step]
  exact add_pos_of_nonneg_of_pos (rest_nonneg hx n).2
    (add_pos_of_nonneg_of_pos (rest_nonneg hx n).1 (odd_pos hx n))

theorem odd_strict (hx : 0 ≤ x) (h : x < y) (hl : 0 < l) : odd x l < odd y l := by
  have both (m : ℕ) : even x m ≤ even y m ∧ (0 < m → odd x m < odd y m) := by
    induction m with
    | zero => simp [even,rest]
    | succ m ih =>
      have he : even x (m+1) < even y (m+1) := by
        rw [even_step,even_step]
        apply add_lt_add_of_le_of_lt ih.1
        exact (mul_lt_mul_of_pos_right h (odd_pos hx m)).trans_le
          (mul_le_mul_of_nonneg_left (odd_mono hx h.le m) (hx.trans h.le))
      refine ⟨he.le,fun _ => ?_⟩
      rw [odd_step,odd_step]
      exact add_lt_add_of_le_of_lt (odd_mono hx h.le m) he
  exact (both l).2 hl

theorem errorAt_strict (hx : 0 ≤ x) (h : x < y) (hl : 0 < l) :
    errorAt l y < errorAt l x := by
  have he := div_lt_div_of_pos_left (by positivity : 0 < (l:ℝ)+1)
    (odd_pos hx l) (odd_strict hx h hl)
  have hy := hx.trans h.le
  have hh : 0 ≤ 1 + ((l:ℝ)+1) / odd y l := by
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (odd_pos hy l).le)
  unfold errorAt
  exact (mul_le_mul_of_nonneg_right (rest_anti hx h.le l).2 hh).trans_lt
    (mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl he)
      (div_pos (rest_pos hx hl) (odd_pos hx l)))

theorem error_strict (hx : 0 ≤ x) (h : x < y) (hl : 0 < l) : error l x < error l y := by
  have hy := hx.trans_lt h
  rcases hx.eq_or_lt with e|e
  · rw [← e,error_zero,error_eq hy,errorAt]
    have h₁ := odd_pos (by positivity : 0 ≤ 1/y) l
    exact mul_pos (div_pos (rest_pos (by positivity) hl) h₁) (by positivity)
  rw [error_eq e,error_eq hy]
  exact errorAt_strict (by positivity) (one_div_lt_one_div_of_lt e h) hl

theorem corrected_strict (hp : 1 ≤ P) (hj : 1 < firstOddAtLeast K) (hx : 0 ≤ x) (h : x < y) :
    reference P K x + rate P (firstOddAtLeast K)*x <
      reference P K y + rate P (firstOddAtLeast K)*y := by
  let j := firstOddAtLeast K
  have hh : reference P K y = scale 1 K ∨ reference P K y = oddGap j (y/(P:ℝ)^2) :=
    min_choice _ _
  rcases hh with he|he
  · rw [he]
    exact add_lt_add_of_le_of_lt (min_le_left _ _) (mul_lt_mul_of_pos_left h (rate_pos hp _))
  have h₁ : 0 < (P:ℝ) := by exact_mod_cast hp
  have h₂ : 0 < j/2 := by unfold j; omega
  have ho : j%2 = 1 := firstOddAtLeast_odd K
  rw [he]
  refine (add_le_add (min_le_right (scale 1 K) (oddGap j (x/(P:ℝ)^2)))
    (le_refl (rate P j*x))).trans_lt ?_
  rw [correct_at ho,correct_at ho]
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
    (error_strict (by positivity) (div_lt_div_of_pos_right h (by positivity)) h₂) (by positivity))

end Patterns.Weighted.Slope
