import Patterns.AxisFlowTransportWindowPriceLoss

/-!
# The last coefficient relative to the free window

The end fraction uses the same lower-order sequence as the
triangular sum. The extra free part in its denominator accounts
for the unused fraction in the price estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def windowLast (p s q t : ℕ) :=
  (p:ℝ)*hitLag (p-1) (boxes p s q) t/boxes p (s+1) (q+1) t

theorem window_last_nn (p s q t : ℕ) : 0 ≤ windowLast p s q t :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (lag_nn (boxes_nn _ _ _) _ _))
    (boxes_nn _ _ _ _)

theorem window_last_mul (hp : 1 ≤ p) (s q t : ℕ) :
    windowLast p s q t*boxes p (s+1) (q+1) t =
      (p:ℝ)*hitLag (p-1) (boxes p s q) t :=
  div_mul_cancel₀ _ (boxes_pos hp _ _ _).ne'

theorem window_last_eq (hp : 1 ≤ p) (s q t : ℕ) :
    windowLast p s q t = (1-boxRatio p (s+1) (q+1) t)*(1-windowShare p s q t) := by
  apply mul_right_cancel₀ (boxes_pos hp (s+1) (q+1) t).ne'
  rw [window_last_mul hp,mul_right_comm _ (1-windowShare p s q t),box_loss_mul hp,
    mul_sub,mul_one,mul_comm _ (windowShare p s q t),window_share_mul hp]
  ring

end Patterns.Weighted.AxisFlow
