import Patterns.AxisFlowTransportWindowPrice

/-!
# Two more bounded parts and the delayed price

The order for the convolution square compares the total and
the excluded part at a displacement of p−1.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_price_step (hp : 2 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    windowPrice p s q t ≤ windowPrice p s (q+2) (p-1+t) := by
  have hp' : 1 ≤ p := by omega
  by_cases ht : p ≤ t
  · have he := boxes_pair_delay hp (by omega : 2 ≤ s+1) q
      (p-1+(t-p)) (p-1+t) (by omega)
    rw [lag_add,lag_add] at he
    rw [windowPrice,windowPrice,div_le_div_iff₀ (boxes_pos hp' _ _ _) (boxes_pos hp' _ _ _),
      boxes_cut p s (q+2) (p-1+t),boxes_cut p s q t,if_pos (by omega : p ≤ p-1+t),if_pos ht,
      show p-1+t-p=p-1+(t-p) by omega]
    linarith only [he]
  rw [window_price_early (by omega : t < p)]
  exact window_price_one hp' _ _ _

end Patterns.Weighted.AxisFlow
