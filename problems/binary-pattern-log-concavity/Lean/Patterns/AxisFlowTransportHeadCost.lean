import Patterns.AxisFlowTransportHeadBudget

/-!
# Payment by the short-length estimate

After multiplication by the squared hit difference the
remaining extra copy of the middle product is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem head_cost (hp : 2 ≤ p) (hs : 1 ≤ s) (hd : 1 ≤ d)
    (he : ((k:ℝ)+1)*(q+1)*(rateHead p s q t*((t:ℝ)+((p:ℝ)-2))*((t:ℝ)+((p:ℝ)-2)+1)) ≤
      A*prevRate p s q t*((s:ℝ)+1)*(s+2)*(t+1)*(t+2)) :
    DirectCost p s q t d (A*prevRate p s q t/(((k:ℝ)+1)*(q+1))) := by
  right
  let R := ((s:ℝ)+1)*(s+2)*(t+1)*(t+2)
  have hr : 0 ≤ R := by unfold R; positivity
  have hu : 0 ≤ (s:ℝ)+q-1 := by
    linarith only [show (1:ℝ) ≤ s by exact_mod_cast hs,Nat.cast_nonneg (α:=ℝ) q]
  have hh : 0 ≤ rateHead p s q t := by unfold rateHead; positivity
  have hx : rateHead p s q t*((t:ℝ)+((p:ℝ)-2))*((t:ℝ)+((p:ℝ)-2)+1) ≤
      A*prevRate p s q t/(((k:ℝ)+1)*(q+1))*R := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold R
    linarith only [he]
  have hy := mul_le_mul_of_nonneg_left hx (sq_nonneg (d:ℝ))
  unfold R at hr hy
  linarith only [hy,hr,mul_le_mul_of_nonneg_left (head_scale hp hd t) hh]

end Patterns.Weighted.AxisFlow
