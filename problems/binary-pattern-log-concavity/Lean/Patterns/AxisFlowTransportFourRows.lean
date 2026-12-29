import Patterns.AxisFlowTransportFourFactors

/-!
# Four positive terms for the rate at large width

The extracted terms all contain the original box count. Cancel it
only at the end, using its positivity also at residual length zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def fourValue (X Y : ℝ) :=
  1/2+31/200*Y/X+29/1000*Y^2/(X*(X+1))+19/5000*Y^3/(X*(X+1)*(X+2))

theorem four_rows (hp : 15 ≤ p) (hs : 16 ≤ s) (q t : ℕ) :
    ((p:ℝ)-1)^2*fourValue ((t:ℝ)+1) (boxScale p s) ≤ prevRate p s q t := by
  have hp' : 1 ≤ p := by omega
  have hB := boxes_nn p s q t
  have h0 := mul_le_mul_of_nonneg_right (four_factor_zero hp') hB
  have h1 := tail_term (Nat.cast_nonneg _) hB (by positivity : 0 < (t:ℝ)+1)
    (four_factor_one hp hs) (tail_trade (by omega : 1 ≤ s) p q t)
  have h2 := tail_term (Nat.cast_nonneg _) hB (by positivity : 0 < ((t:ℝ)+1)*(t+2))
    (four_factor_two hp hs) (tail_trade_two (by omega : 2 ≤ s) p q t)
  have h3 := tail_term (Nat.cast_nonneg _) hB (by positivity : 0 < ((t:ℝ)+1)*(t+2)*(t+3))
    (four_factor_three hp hs) (tail_trade_three (by omega : 3 ≤ s) p q t)
  rw [prevRate,le_div_iff₀ (boxes_pos hp' _ _ _),fourValue,
    show (t:ℝ)+1+1=t+2 by ring,show (t:ℝ)+1+2=t+3 by ring]
  apply le_trans _ (boxes_four (by omega : 6 ≤ p) (by omega : 5 ≤ s) q t)
  simp only [mul_add,add_mul] at h0 h1 h2 h3 ⊢
  exact add_le_add (add_le_add (add_le_add h0 h1) h2) h3

theorem four_floor (hp : 15 ≤ p) (hs : 16 ≤ s) (q t : ℕ) :
    2/25*boxScale p s^2*((p:ℝ)-1)^2 ≤ ((t:ℝ)+1)^2*prevRate p s q t := by
  have h := four_scalar (by linarith only [Nat.cast_nonneg (α:=ℝ) t] : 1 ≤ (t:ℝ)+1)
    (box_scale_bound hp hs)
  change 2/25*boxScale p s^2 ≤ ((t:ℝ)+1)^2*fourValue ((t:ℝ)+1) (boxScale p s) at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ((p:ℝ)-1)),
    mul_le_mul_of_nonneg_left (four_rows hp hs q t) (sq_nonneg ((t:ℝ)+1))]

end Patterns.Weighted.AxisFlow
