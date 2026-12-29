import Patterns.AxisFlowPivotShare

/-!
# An exact expression for the fraction with an empty free part

The level at t−1 determines the probability of a zero in a
specified free position. Truncated subtraction also covers t = 0.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_level_fraction (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    (windowLevel p s q (t-1)+t)*boxes p (s-1) q t =
      windowLevel p s q (t-1)*boxes p s q t := by
  cases t with
  | zero =>
    rw [boxes_zero hp,boxes_zero hp,Nat.cast_zero,add_zero]
  | succ t =>
    have hh : boxes p s q (t+1) = boxes p s q t + boxes p (s-1) q (t+1) := by
      simpa only [Nat.sub_add_cancel hs] using boxes_next p (s-1) q t
    rw [Nat.add_sub_cancel,Nat.cast_succ,hh,add_mul,mul_add,window_level_mul hp hs,add_comm]

theorem window_level_pos (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    0 < windowLevel p s q t :=
  lt_of_lt_of_le (by exact_mod_cast (show 0 < s by omega)) (window_level_lower hp hs _ _)

end Patterns.Weighted.AxisFlow
