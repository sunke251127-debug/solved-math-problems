import Patterns.AxisFlowPivotBalanceTest

/-!
# Conditioning the hit variance on one total

The nonnegative weight may be supported on one antidiagonal. Writing
the bound as a cross-multiplied inequality also covers an empty group.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem HitULC.fixed_spread (hc : HitULC r f) (ht : f N=0) (h : ℕ) :
    (2*(r:ℝ)-1)*hitGrid N (fun i j =>
      if i+j=h then ((i:ℝ)-j)^2*(f i*f j) else 0) ≤
    (h:ℝ)*(2*(r:ℝ)-h)*hitGrid N (fun i j =>
      if i+j=h then f i*f j else 0) := by
  let b : Coeffs := fun i => if i=h then 1 else 0
  have hb : ∀ i, 0 ≤ b i := by intro i; unfold b; split <;> norm_num
  have he (i j : ℕ) :
      (2*(r:ℝ)-1)*(if i+j=h then ((i:ℝ)-j)^2*(f i*f j) else 0)-
        (h:ℝ)*(2*(r:ℝ)-h)*(if i+j=h then f i*f j else 0) =
      2*(b (i+j)*slotSpread r i j*(f i*f j)) := by
    unfold b slotSpread hitSpread
    by_cases ha : i+j=h
    · rw [if_pos ha,if_pos ha,if_pos ha,← ha,Nat.cast_add]
      ring
    simp only [if_neg ha,mul_zero,zero_mul,sub_zero]
  have hs := mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) (hc.spread ht hb)
  rw [← sub_nonpos]
  simp only [hitGrid,mul_sum,← sum_sub_distrib,he] at hs ⊢
  exact hs

end Patterns.Weighted.AxisFlow
