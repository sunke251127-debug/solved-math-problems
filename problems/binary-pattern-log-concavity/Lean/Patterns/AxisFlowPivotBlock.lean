import Patterns.AxisFlowPivotRamp

/-!
# A block of consecutive lengths

Sum the one-step losses and use monotonicity in both
length and the number of bounded slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem block (hp : 7 ≤ p) (hs : 1 ≤ s) (q t d : ℕ) :
    (s:ℝ)*(p-2:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) q (t+d)) ≤
      (d:ℝ)*(2-4/(p:ℝ))*windowShare p (s+1) q t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := window_share_time (by omega : 1 ≤ p) (s+1) q (Nat.le_add_right t d)
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,step hp hs q (t+d),
      mul_le_mul_of_nonneg_left he (loss_pos hp).le]

theorem delay (hp : 7 ≤ p) (hs : 1 ≤ s)
    (hq : q ≤ u) (t : ℕ) :
    (s:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) u (t+(p-2))) ≤
      (2-4/(p:ℝ))*windowShare p (s+1) q t := by
  have he := block hp hs q t (p-2)
  have hw := window_share_gate (by omega : 1 ≤ p) hq (s+1) (t+(p-2))
  rw [Nat.cast_sub (by omega : 2 ≤ p)] at he
  push_cast at he
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hw (windowShare p (s+1) q t)) (Nat.cast_nonneg (α:=ℝ) s))
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)-2 by
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < p)))
  linarith only [he]

end WindowSlope

end Patterns.Weighted.AxisFlow
