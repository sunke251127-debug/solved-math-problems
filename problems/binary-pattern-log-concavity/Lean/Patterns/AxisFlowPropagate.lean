import Patterns.AxisFlowPrefix

/-!
# Transporting the finite boundary table to arbitrary lengths

For one and two removed pairs keep one copy of the double
tile on the right of the comparison. The empty part of the
support is handled before applying the order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p c n : ℕ}

theorem prefix_estimate (hp : p=2 ∨ p=3) (hb : m.boundary=1)
    (hl : 2 ≤ c) (hu : c ≤ 5) (hn : c+5 ≤ n) :
    10*(unitPart ⊛ tiles m p c 1) n ≤
      (if c ≤ 3 then (21:ℝ) else 30)*ordinary m p c 1 n := by
  have he := (first_smooth m p c).keep (unit_step_order p) (c+5) n hn
  have ht : 0 < ordinary m p c 1 (c+5) := by
    rw [base_eq hb]
    exact_mod_cast (tip_table hp hl hu).1
  have hs : 10*(unitPart ⊛ tiles m p c 1) (c+5) ≤
      (if c ≤ 3 then (21:ℝ) else 30)*ordinary m p c 1 (c+5) := by
    rw [tip_eq hb,base_eq hb]
    have hv := (tip_table hp hl hu).2
    split_ifs at hv ⊢ <;> exact_mod_cast hv
  apply le_of_mul_le_mul_right _ ht
  have hh := mul_le_mul_of_nonneg_right hs (ordinary_nn m p c 1 n)
  unfold ordinary at hh ⊢
  linarith only [he,hh]

theorem penalty_estimate (hp : p=2 ∨ p=3) (hb : m.boundary=1)
    (hl : 2 ≤ c) (hu : c ≤ 5) (n : ℕ) :
    10*penalty m p c n ≤
      (if c ≤ 3 then (21:ℝ) else 30)*ordinary m p c 1 n*lastDouble p c n := by
  rcases lt_or_ge n (c+5) with hn|hn
  · rw [low_loss (by omega) hn,mul_zero]
    exact mul_nonneg (mul_nonneg (by split <;> norm_num) (ordinary_nn _ _ _ _ _))
      (double_nn _ _ _)
  calc
    _ ≤ 10*((unitPart ⊛ tiles m p c 1) n * lastDouble p c n) :=
      mul_le_mul_of_nonneg_left (capped_loss hb _ _) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (prefix_estimate hp hb hl hu hn) (double_nn _ _ _)

end Patterns.Weighted.AxisFlow
