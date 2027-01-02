import Patterns.AxisFlowTransportFirstRay

/-!
# How a free part changes the last term of a window

An extra free part moves mass away from the longest delay.
Adding one free and one bounded part therefore increases the
first moment per free part whenever q ≤ s.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_share_free (hp : 1 ≤ p) (s q t : ℕ) :
    windowShare p s q t ≤ windowShare p (s+1) q t := by
  have he := peak (window_order hp s q) reservoir_base.nn t
  rw [lag_right,← boxes_sum,← boxes_sum] at he
  rw [windowShare,windowShare]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) p)]

theorem window_share_raise (hp : 1 ≤ p) (s q t : ℕ) :
    windowShare p s (q-1) (t+1) ≤ windowShare p (s+1) q (t-1) :=
  (window_share_time hp s (q-1) (by omega : t-1 ≤ t+1)).trans
    ((window_share_gate hp (by omega : q-1 ≤ q) s (t-1)).trans (window_share_free hp s q (t-1)))

theorem window_level_raise (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s) (t : ℕ) :
    ((s:ℝ)+1)*windowLevel p s q (t+1) ≤
      s*windowLevel p (s+1) (q+1) (t-1) := by
  have hu : (q:ℝ) ≤ s := by exact_mod_cast hq
  rw [windowLevel,windowLevel,Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left (window_share_raise hp s q t)
    (show 0 ≤ (s:ℝ)*(q+1) by positivity),
    mul_le_mul_of_nonneg_right hu (window_share_nn hp hs (q-1) (t+1))]

end Patterns.Weighted.AxisFlow
