import Patterns.SlopeLoss

/-!
# Positive factors of the reversed odd polynomial

Write the reversed polynomial as a product of consecutive
ratios. The derivative of each ratio is positive and decreasing.
All the bounds here include reciprocal weight zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Slope

variable {x y : ℝ}

def factor : ℕ → ℝ → ℝ
  | 0 => fun x => 2+x
  | m+1 => fun x => 2+x-(factor m x)⁻¹

def speed : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | m+1 => fun x => 1 + speed m x / (factor m x)^2

theorem factor_bound (hx : 0 ≤ x) (m : ℕ) : 1+x ≤ factor m x := by
  induction m with
  | zero => rw [factor]; linarith
  | succ m ih =>
    have h : 1 ≤ factor m x := by linarith
    have he := one_div_le_one_div_of_le one_pos h
    rw [one_div,one_div,inv_one] at he
    rw [factor]
    linarith

theorem factor_pos (hx : 0 ≤ x) (m : ℕ) : 0 < factor m x :=
  (show 0 < 1+x by positivity).trans_le (factor_bound hx m)

theorem factor_mono (hx : 0 ≤ x) (h : x ≤ y) (m : ℕ) :
    factor m x ≤ factor m y := by
  induction m with
  | zero => simp only [factor]; linarith
  | succ m ih =>
    have he := one_div_le_one_div_of_le (factor_pos hx m) ih
    simp only [one_div] at he
    simp only [factor]
    exact sub_le_sub (by linarith) he

theorem speed_pos (hx : 0 ≤ x) (m : ℕ) : 0 < speed m x := by
  induction m with
  | zero => exact one_pos
  | succ m ih =>
    rw [speed]
    exact add_pos one_pos (div_pos ih (sq_pos_of_pos (factor_pos hx m)))

theorem speed_anti (hx : 0 ≤ x) (h : x ≤ y) (m : ℕ) :
    speed m y ≤ speed m x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hp := factor_pos hx m
    exact add_le_add le_rfl (div_le_div₀ (speed_pos hx m).le ih (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le (factor_mono hx h m) 2))

theorem factor_step (hx : 0 ≤ x) (m : ℕ) :
    odd x (m+1) = odd x m * factor m x := by
  induction m with
  | zero =>
    rw [odd_step,even_step]
    simp [odd,even,rest,factor]
    <;> ring
  | succ m ih =>
    have he : odd x (m+1) * (factor m x)⁻¹ = odd x m := by
      rw [ih,mul_assoc,mul_inv_cancel₀ (factor_pos hx m).ne',mul_one]
    rw [factor,mul_sub,he,odd_step x (m+1),even_step x (m+1)]
    linarith only [odd_step x m]

end Patterns.Weighted.AxisBand
