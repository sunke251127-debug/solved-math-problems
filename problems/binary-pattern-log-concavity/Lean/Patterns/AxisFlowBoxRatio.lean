import Patterns.AxisFlowCountBoxes

/-!
# Trading a free coordinate for one unit of slack

Two consecutive trades control the left and right
neighbors at a fixed dimer count. The bounds differ
only by the number of bounded coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem trade (p s q t : ℕ) :
    ((s:ℝ)+1)*boxes p (s+1) q t ≤ ((t:ℝ)+1)*boxes p s q (t+1) ∧
    ((t:ℝ)+1)*boxes p s q (t+1) ≤ ((s:ℝ)+q+1)*boxes p (s+1) q t := by
  have ht := boxes_top p (s+1) q t
  have hb := boxes_bottom p (s+1) q t
  rw [Nat.cast_succ,boxes_next] at ht hb
  constructor <;> linarith only [ht,hb]

theorem double_trade (p s q t : ℕ) :
    ((s:ℝ)+1)*(s+2)*boxes p (s+2) q t ≤
      ((t:ℝ)+1)*(t+2)*boxes p s q (t+2) ∧
    ((t:ℝ)+1)*(t+2)*boxes p s q (t+2) ≤
      ((s:ℝ)+q+1)*(s+q+2)*boxes p (s+2) q t := by
  obtain ⟨hl,hu⟩ := trade p s q (t+1)
  obtain ⟨hl',hu'⟩ := trade p (s+1) q t
  rw [Nat.cast_succ] at hl hu hl' hu'
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (t:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left hl' (show 0 ≤ (s:ℝ)+1 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (t:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ (s:ℝ)+q+1 by positivity)]

theorem prefix_bounds (p s q t : ℕ) :
    ((t:ℝ)+s+q+1)*boxes p s q t ≤ ((s:ℝ)+q+1)*boxes p (s+1) q t ∧
    ((s:ℝ)+1)*boxes p (s+1) q t ≤ ((t:ℝ)+s+1)*boxes p s q t := by
  cases t with
  | zero => simp [boxes_sum,prefix_eval]
  | succ t =>
    obtain ⟨hl,hu⟩ := trade p s q t
    rw [boxes_next,Nat.cast_succ]
    constructor <;> linarith only [hl,hu]

theorem delay_le (p s q t d : ℕ) :
    ((t:ℝ)+d+d*s)*boxes p s q t ≤ ((t:ℝ)+d)*boxes p s q (t+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := boxes_bottom p s q (t+d)
    have hm := boxes_increasing p s q (Nat.le_add_right t d)
    rw [Nat.cast_add] at ht
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith only [ih,ht,hm,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) s)]

end Patterns.Weighted.AxisFlow
