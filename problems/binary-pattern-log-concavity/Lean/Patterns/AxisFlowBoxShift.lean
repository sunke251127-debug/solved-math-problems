import Patterns.AxisFlowBoxRatio

/-!
# The two adjacent coefficients without moving dimers

The truncated coordinate costs at most one explicit
factor on the left. On the right either forget its
bound or count its p possible values directly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem gate_fraction (p s q t : ℕ) :
    (p:ℝ)*((s:ℝ)+1)*boxes p (s+1) q t ≤
    ((t:ℝ)+p*(s+1))*boxes p s (q+1) t := by
  rw [boxes_cut]
  split
  next h =>
    have hh := delay_le p (s+1) q (t-p) p
    rw [Nat.sub_add_cancel h,Nat.cast_sub h,Nat.cast_succ] at hh
    linarith! only [hh]
  next =>
    rw [sub_zero]
    linarith! only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (boxes_nn p (s+1) q t)]

theorem left_component (hp : 1 ≤ p) (s q t : ℕ) :
    ((t:ℝ)+1)*(t+2)*boxes p s q (t+2) ≤
      ((s:ℝ)+q+1)*(s+q+2)*(1+t/((p:ℝ)*(s+2)))*boxes p (s+1) (q+1) t := by
  apply le_trans (double_trade p s q t).2
  rw [mul_assoc _ (1+_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := gate_fraction p (s+1) q t
  rw [Nat.cast_succ] at hh
  rw [add_mul,one_mul,div_mul_eq_mul_div,add_comm (boxes p (s+1) (q+1) t),← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith! only [hh]

theorem right_component (p s q t : ℕ) :
    ((s:ℝ)+1)*(s+2)*boxes p (s+1) (q+1) t ≤
      ((t:ℝ)+1)*(t+2)*boxes p s q (t+2) ∧
    ((s:ℝ)+1)*(s+t+2)*boxes p (s+1) (q+1) t ≤
      p*((t:ℝ)+1)*(t+2)*boxes p s q (t+2) := by
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left (boxes_gate_le p (s+1) q t)
      (by positivity)) (double_trade p s q t).1
  have hu := boxes_times p (s+1) q t
  have hl := (trade p s q t).1
  have ht := boxes_bottom p s q (t+1)
  rw [Nat.cast_succ] at ht
  linarith! only [mul_le_mul_of_nonneg_left hu (show 0 ≤ ((s:ℝ)+1)*(s+t+2) by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (p:ℝ)*(s+t+2) by positivity),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (p:ℝ)*(t+1) by positivity)]

end Patterns.Weighted.AxisFlow
