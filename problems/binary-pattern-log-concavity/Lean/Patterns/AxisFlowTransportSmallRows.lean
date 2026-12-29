import Patterns.AxisFlowTransportSmallFactors

/-!
# A lower bound independent of the capped part count

Use all four terms in the short expansion, so that the estimate
survives near the support boundary as well as at long lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def smallValue (X Y : ℝ) :=
  1/2+13/100*Y/X+9/500*Y^2/(X*(X+1))+1/800*Y^3/(X*(X+1)*(X+2))

theorem small_rows (hp : 24 ≤ p) (hs : 4 ≤ s) (q t : ℕ) :
    ((p:ℝ)-1)^2*smallValue ((t:ℝ)+1) (boxScale p s) ≤ prevRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have hB := boxes_nn p s q t
  have h0 := mul_le_mul_of_nonneg_right (four_factor_zero hp') hB
  have h1 := tail_term (Nat.cast_nonneg _) hB (by positivity : 0 < (t:ℝ)+1)
    (small_factor_one hp hs) (tail_trade (by omega : 1 ≤ s) p q t)
  have h2 := tail_term (Nat.cast_nonneg _) hB (by positivity : 0 < ((t:ℝ)+1)*(t+2))
    (small_factor_two hp hs) (tail_trade_two (by omega : 2 ≤ s) p q t)
  have h3 := tail_term (Nat.cast_nonneg _) hB (by positivity : 0 < ((t:ℝ)+1)*(t+2)*(t+3))
    (small_factor_three hp hs) (tail_trade_three (by omega : 3 ≤ s) p q t)
  rw [prevRate,le_div_iff₀ (boxes_pos hp' _ _ _),smallValue,
    show (t:ℝ)+1+1=t+2 by ring,show (t:ℝ)+1+2=t+3 by ring]
  apply le_trans _ (short_triangle (by omega : 5 ≤ p) hs q t)
  simp only [mul_add,add_mul] at h0 h1 h2 h3 ⊢
  exact add_le_add (add_le_add (add_le_add h0 h1) h2) h3

end Patterns.Weighted.AxisFlow
