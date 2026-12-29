import Patterns.AxisFlowTransportWindowLastScale

/-!
# A moment as a free count plus a bounded contribution

The share at index q−1 is used even when q is zero. In that
case the share is multiplied by zero. This keeps all formulas
valid at the first index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def windowLevel (p s q t : ℕ) := (s:ℝ)+q*windowShare p s (q-1) t

theorem window_level_mul (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    windowLevel p s q t*boxes p s q t = ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  rw [windowLevel,boxes_step_moment hp hs]
  cases q with
  | zero => simp
  | succ q =>
    rw [Nat.add_sub_cancel,add_mul,mul_assoc _ (windowShare _ _ _ _),
      window_share_mul hp]
    ring

theorem window_level_le (p s q t : ℕ) : windowLevel p s q t ≤ (s:ℝ)+q := by
  unfold windowLevel
  linarith only [mul_le_mul_of_nonneg_left (window_share_le p s (q-1) t)
    (Nat.cast_nonneg (α:=ℝ) q)]

theorem window_level_lower (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    (s:ℝ) ≤ windowLevel p s q t := by
  rw [windowLevel]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (window_share_nn hp hs _ _))

theorem window_level_nn (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    0 ≤ windowLevel p s q t :=
  (Nat.cast_nonneg _).trans (window_level_lower hp hs q t)

end Patterns.Weighted.AxisFlow
