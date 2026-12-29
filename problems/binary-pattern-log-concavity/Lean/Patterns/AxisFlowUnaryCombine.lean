import Patterns.AxisFlowUnaryMinor

/-!
# Preserving the strict score after the tail estimate

The minor has relative separation at least one in
a thousand. A loss of one part in five thousand on
each of the four factors still leaves a strict gap.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_combine (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 ≤ w) (hb : 0 ≤ B)
    (hl : (1-1/5000)*u ≤ A) (hm : (1-1/5000)*B ≤ v) (hr : (1-1/5000)*w ≤ C)
    (hd : 1000*(A*C) ≤ 999*B^2) : 1 < ((↑(10000:ℕ):ℝ)+1)*(1-u*w/v^2) := by
  have he : (0:ℝ) ≤ 1-1/5000 := by norm_num
  have h₁ := mul_le_mul hl hr (mul_nonneg he hw) ((mul_nonneg he hu).trans hl)
  have h₂ := mul_self_le_mul_self (mul_nonneg he hb) hm
  rw [Nat.cast_ofNat,mul_sub,mul_one,← mul_div_assoc,lt_sub_comm,div_lt_iff₀ (by positivity)]
  linarith only [h₁,h₂,hd,(show 0 < v^2 by positivity)]

end Patterns.Weighted.AxisFlow
