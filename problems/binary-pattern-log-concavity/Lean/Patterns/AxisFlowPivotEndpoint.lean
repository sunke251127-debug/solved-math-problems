import Patterns.AxisFlowPivotMean

/-!
# Bounding the final bounded slot

Reverse the complete window and compare every term to the
first via the geometric lower bound. There is no additive
loss in the resulting estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SevenMoment

theorem complete (hp : 7 ≤ p) (ht : p-1 ≤ t) (s q : ℕ) :
    8*p*((s:ℝ)/t)*boxes p s q (t-(p-1)) ≤ boxes p s (q+1) t := by
  apply le_trans (mul_le_mul_of_nonneg_right (average hp (by positivity : 0 ≤ (s:ℝ)/t))
    (boxes_nn p s q (t-(p-1))))
  rw [boxes,gate_eval,sum_mul]
  apply le_trans _ (sum_range_reflect (fun i => if i ≤ t then boxes p s q (t-i) else 0) p).le
  apply sum_le_sum
  intro i hi
  have hh := mem_range.mp hi
  rw [if_pos (by omega : p-1-i ≤ t),show t-(p-1-i)=t-(p-1)+i by omega]
  exact power (by omega) (by omega) p s q

theorem endpoint (hp : 7 ≤ p) (s q t : ℕ) :
    8*(s:ℝ)*(p*hitLag (p-1) (boxes p s q) t) ≤ (t:ℝ)*boxes p s (q+1) t := by
  by_cases ht : p-1 ≤ t
  · rw [hitLag,if_pos ht]
    have hh := complete hp ht s q
    have : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    field_simp at hh
    linarith only [hh]
  rw [hitLag,if_neg ht,mul_zero,mul_zero]
  exact mul_nonneg (by positivity) (boxes_nn _ _ _ _)

theorem trade (hp : 7 ≤ p) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (ha : (q:ℝ) ≤ 8*A*s) (t : ℕ) :
    ((s:ℝ)+q-A*t)*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have he := endpoint hp s (q-1) t
  rw [Nat.sub_add_cancel hq] at he
  rw [boxes_step_moment (by omega : 1 ≤ p) hs]
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by exact_mod_cast (show 0 < s by omega))
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (boxes_nn p s q t))]

end SevenMoment

end Patterns.Weighted.AxisFlow
