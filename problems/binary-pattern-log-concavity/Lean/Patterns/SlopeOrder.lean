import Patterns.SlopePair

/-!
# Monotonicity of two relative remainders

For x ≤ y the successive ratios of the odd entries are ordered.
Divide the remainder recursion by the next odd entry to obtain two
inequalities in the opposite direction.
-/

noncomputable section
namespace Patterns.Weighted.Slope

variable {x y : ℝ}

theorem odd_mono (hx : 0 ≤ x) (h : x ≤ y) (l : ℕ) : odd x l ≤ odd y l := by
  suffices even x l ≤ even y l ∧ odd x l ≤ odd y l from this.2
  induction l with
  | zero => simp [even,odd,rest]
  | succ l ih =>
    have hh : even x (l+1) ≤ even y (l+1) := by
      rw [even_step,even_step]
      exact add_le_add ih.1 (mul_le_mul h ih.2 (odd_pos hx _).le (hx.trans h))
    rw [odd_step,odd_step]
    exact ⟨hh,add_le_add ih.2 hh⟩

theorem cross (hx : 0 ≤ x) (h : x ≤ y) (l : ℕ) :
    even x l * odd y l ≤ even y l * odd x l := by
  induction l with
  | zero => simp [even,odd,rest]
  | succ l ih =>
    rw [odd_step,odd_step,even_step,even_step]
    linarith only [ih,mul_le_mul_of_nonneg_right h
      (mul_pos (odd_pos hx l) (odd_pos (hx.trans h) l)).le]

theorem ratio (hx : 0 ≤ x) (h : x ≤ y) (l : ℕ) :
    odd y l / odd y (l+1) ≤ odd x l / odd x (l+1) := by
  rw [div_le_div_iff₀ (odd_pos (hx.trans h) _) (odd_pos hx _),
    odd_step,odd_step,even_step,even_step]
  linarith only [cross hx h l,mul_le_mul_of_nonneg_right h
    (mul_pos (odd_pos hx l) (odd_pos (hx.trans h) l)).le]

theorem lift (hx : 0 ≤ x) (h : x ≤ y) (l : ℕ) {a b : ℝ}
    (hb : 0 ≤ b) (he : b / odd y l ≤ a / odd x l) :
    b / odd y (l+1) ≤ a / odd x (l+1) := by
  have hy := hx.trans h
  have hh := mul_le_mul_of_nonneg_right he
    (div_nonneg (odd_pos hy l).le (odd_pos hy (l+1)).le)
  have hu := mul_le_mul_of_nonneg_left (ratio hx h l)
    ((div_nonneg hb (odd_pos hy l).le).trans he)
  have hr := hh.trans hu
  have cancel (u v w : ℝ) (hv : 0 < v) : u/v * (v/w) = u/w := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hv.ne']
  rwa [cancel _ _ _ (odd_pos hy l),cancel _ _ _ (odd_pos hx l)] at hr

theorem rest_anti (hx : 0 ≤ x) (h : x ≤ y) (l : ℕ) :
    (rest y l).1 / odd y l ≤ (rest x l).1 / odd x l ∧
    (rest y l).2 / odd y l ≤ (rest x l).2 / odd x l := by
  induction l with
  | zero => simp [rest]
  | succ l ih =>
    have hl : (rest y (l+1)).1 / odd y l ≤ (rest x (l+1)).1 / odd x l := by
      rw [left_step,left_step,add_div,add_div,
        div_self (odd_pos (hx.trans h) _).ne',div_self (odd_pos hx _).ne']
      exact add_le_add ih.1 le_rfl
    have hr : (rest y (l+1)).2 / odd y l ≤ (rest x (l+1)).2 / odd x l := by
      rw [right_step,right_step,add_div,add_div]
      exact add_le_add ih.2 hl
    have hs := rest_nonneg (hx.trans h) (l+1)
    exact ⟨lift hx h l hs.1 hl,lift hx h l hs.2 hr⟩

end Patterns.Weighted.Slope
