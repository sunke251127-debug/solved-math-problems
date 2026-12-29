import Patterns.AxisFlowTransportWindowDelay

/-!
# The ratio between a free and a bounded part

Change one bounded part into a free part. The price is one
until the first excluded length, then the delayed tail determines it.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def windowPrice (p s q t : ℕ) :=
  boxes p (s+1) q t / boxes p s (q+1) t

theorem window_price_mul (hp : 1 ≤ p) (s q t : ℕ) :
    windowPrice p s q t*boxes p s (q+1) t = boxes p (s+1) q t :=
  div_mul_cancel₀ _ (boxes_pos hp _ _ _).ne'

theorem window_price_pos (hp : 1 ≤ p) (s q t : ℕ) :
    0 < windowPrice p s q t :=
  div_pos (boxes_pos hp _ _ _) (boxes_pos hp _ _ _)

theorem window_price_one (hp : 1 ≤ p) (s q t : ℕ) :
    1 ≤ windowPrice p s q t := by
  rw [windowPrice,le_div_iff₀ (boxes_pos hp _ _ _),one_mul]
  exact boxes_gate_le p s q t

theorem window_price_early (ht : t < p) (s q : ℕ) :
    windowPrice p s q t = 1 := by
  rw [windowPrice,boxes_cut,if_neg (not_le.mpr ht),sub_zero,
    div_self (boxes_pos (by omega : 1 ≤ p) _ _ _).ne']

theorem window_cut (p s q t : ℕ) :
    boxes p s (q+1) t = boxes p (s+1) q t-hitLag p (boxes p (s+1) q) t :=
  boxes_cut p s q t

end Patterns.Weighted.AxisFlow
