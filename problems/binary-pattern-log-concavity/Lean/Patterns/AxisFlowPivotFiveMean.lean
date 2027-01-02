import Patterns.AxisFlowPivotPaceAhead

/-!
# A lower bound for the five powers

The sum of the first five powers of one plus x dominates 25x
for x nonnegative. This controls the loss at the last gate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem average (hx : 0 ≤ x) :
    25*x ≤ ∑ i ∈ range 5, (1+x)^i := by
  simp only [sum_range_succ,sum_range_zero]
  rw [← sub_nonneg]
  apply le_trans (show 0 ≤ (15+5*x)*(x-14/25)^2 by positivity)
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem complete (ht : 4 ≤ t) (s q : ℕ) :
    25*((s:ℝ)/t)*boxes 5 s q (t-4) ≤ boxes 5 s (q+1) t := by
  apply le_trans (mul_le_mul_of_nonneg_right (average (by positivity : 0 ≤ (s:ℝ)/t))
    (boxes_nn 5 s q (t-4)))
  rw [boxes,gate_eval,sum_mul]
  apply le_trans _ (sum_range_reflect (fun i => if i ≤ t then boxes 5 s q (t-i) else 0) 5).le
  apply sum_le_sum
  intro i hi
  have hh := mem_range.mp hi
  rw [if_pos (by omega : 5-1-i ≤ t),show t-(5-1-i)=t-4+i by omega]
  exact SevenMoment.power (by omega) (by omega) 5 s q

theorem endpoint (s q t : ℕ) :
    25*(s:ℝ)*hitLag 4 (boxes 5 s q) t ≤ (t:ℝ)*boxes 5 s (q+1) t := by
  by_cases ht : 4 ≤ t
  · rw [hitLag,if_pos ht]
    have hh := complete ht s q
    have : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    field_simp at hh
    linarith only [hh]
  rw [hitLag,if_neg ht,mul_zero]
  exact mul_nonneg (by positivity) (boxes_nn _ _ _ _)

theorem trade (hs : 1 ≤ s) (hq : 1 ≤ q)
    (ha : (q:ℝ) ≤ 5*A*s) (t : ℕ) :
    ((s:ℝ)+q-A*t)*boxes 5 s q t ≤ ((t:ℝ)+1)*boxes 5 (s-1) q (t+1) := by
  have he := endpoint s (q-1) t
  rw [Nat.sub_add_cancel hq] at he
  rw [boxes_step_moment (by decide : 1 ≤ 5) hs,show (5:ℕ)-1=4 by decide]
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by exact_mod_cast (show 0 < s by omega))
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (boxes_nn 5 s q t))]

end FiveMoment

end Patterns.Weighted.AxisFlow
