import Patterns.AxisFlowTransportWindowOne

/-!
# A block of p−2 steps

Apply the one-step bound using the initial share throughout
and cancel the common displacement. Additional bounded parts
can only increase the share.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_block (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 1 ≤ s) (q t d : ℕ) :
    (s:ℝ)*(p-2:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) q (t+d)) ≤
      (d:ℝ)*windowCost p*windowShare p (s+1) q t := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := window_share_time (by omega : 1 ≤ p) (s+1) q (Nat.le_add_right t d)
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,window_one hp hu hs q (t+d),
      mul_le_mul_of_nonneg_left he (window_cost_pos p).le]

theorem window_delay (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 1 ≤ s)
    (hq : q ≤ u) (t : ℕ) :
    (s:ℝ)*(windowShare p (s+1) q t-windowShare p (s+1) u (t+(p-2))) ≤
      windowCost p*windowShare p (s+1) q t := by
  have he := window_block hp hu hs q t (p-2)
  have hw := window_share_gate (by omega : 1 ≤ p) hq (s+1) (t+(p-2))
  rw [Nat.cast_sub (by omega : 2 ≤ p)] at he
  push_cast at he
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hw (windowShare p (s+1) q t)) (Nat.cast_nonneg (α:=ℝ) s))
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)-2 by
    exact sub_pos.mpr (by exact_mod_cast (by omega : 2 < p)))
  linarith only [he]

end Patterns.Weighted.AxisFlow
