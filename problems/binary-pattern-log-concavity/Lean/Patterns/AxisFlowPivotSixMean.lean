import Patterns.AxisFlowPivotTwoWidths

/-!
# The last slot at width six

At six terms the normalized geometric bound is forty.
Reversing the window transfers it to the final slot at
every positive length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

theorem average (hx : 0 ≤ x) :
    40*x ≤ ∑ i ∈ range 6, (1+x)^i := by
  simp only [sum_range_succ,sum_range_zero]
  rw [← sub_nonneg]
  apply le_trans (show 0 ≤ (129/4+57/4*x)*(x-43/100)^2 by positivity)
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem complete (ht : 5 ≤ t) (s q : ℕ) :
    40*((s:ℝ)/t)*boxes 6 s q (t-5) ≤ boxes 6 s (q+1) t := by
  apply le_trans (mul_le_mul_of_nonneg_right (average (by positivity : 0 ≤ (s:ℝ)/t))
    (boxes_nn 6 s q (t-5)))
  rw [boxes,gate_eval,sum_mul]
  apply le_trans _ (sum_range_reflect (fun i => if i ≤ t then boxes 6 s q (t-i) else 0) 6).le
  apply sum_le_sum
  intro i hi
  have hh := mem_range.mp hi
  rw [if_pos (by omega : 6-1-i ≤ t),show t-(6-1-i)=t-5+i by omega]
  exact SevenMoment.power (by omega) (by omega) 6 s q

theorem endpoint (s q t : ℕ) :
    40*(s:ℝ)*hitLag 5 (boxes 6 s q) t ≤ (t:ℝ)*boxes 6 s (q+1) t := by
  by_cases ht : 5 ≤ t
  · rw [hitLag,if_pos ht]
    have hh := complete ht s q
    have : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    field_simp at hh
    linarith only [hh]
  rw [hitLag,if_neg ht,mul_zero]
  exact mul_nonneg (by positivity) (boxes_nn _ _ _ _)

theorem trade (hs : 1 ≤ s) (hq : 1 ≤ q)
    (ha : 3*(q:ℝ) ≤ 20*A*s) (t : ℕ) :
    ((s:ℝ)+q-A*t)*boxes 6 s q t ≤ ((t:ℝ)+1)*boxes 6 (s-1) q (t+1) := by
  have he := endpoint s (q-1) t
  rw [Nat.sub_add_cancel hq] at he
  rw [boxes_step_moment (by decide : 1 ≤ 6) hs,show (6:ℕ)-1=5 by decide]
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by exact_mod_cast (show 0 < s by omega))
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (boxes_nn 6 s q t))]

end SixMoment

end Patterns.Weighted.AxisFlow
