import Patterns.AxisFlowTransportTenHead

/-!
# The short branch of the width ten certificate

Cancel the surplus slot factor only after applying the short
polynomial estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ten_short_floor (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (ht : t ≤ 15) :
    400*(((s:ℝ)+q+1)*(s+q)*((s:ℝ)+q-1)) ≤
      ((s:ℝ)+q+5)*((t:ℝ)+1)*(t+2)*prevRate 10 s q t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := ten_short_square hx (Nat.cast_nonneg (α:=ℝ) t) (by exact_mod_cast ht)
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+3 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left (ten_floor hs hq hr t)
    (show 0 ≤ (s:ℝ)+q+5 by positivity)]

theorem ten_small (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (hd : 1 ≤ d) (ht : t ≤ 15) (hw : t ≤ 8*d) :
    DirectCost 10 s q t d (fullCost 10 k s q t (11/12)) := by
  let V := rateHead 10 s q t*((t:ℝ)+8*d)*((t:ℝ)+8*d+1)
  have h : ((s:ℝ)+q+1)*V ≤
      11/12*((s:ℝ)+q+5)*((t:ℝ)+1)*(t+2)*prevRate 10 s q t*(d:ℝ)^2 := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (ten_head_product (hk.trans hs) q ht hd hw)
      (show 0 ≤ (s:ℝ)+q+1 by positivity),mul_le_mul_of_nonneg_right
        (ten_short_floor (hk.trans hs) hq (hr.trans hs) ht) (sq_nonneg (d:ℝ))]
  have hu : 0 ≤ (s:ℝ)+q-1 := by
    linarith only [show (4:ℝ) ≤ s by exact_mod_cast (hk.trans hs),Nat.cast_nonneg (α:=ℝ) q]
  have hv : 0 ≤ V := by unfold V rateHead; positivity
  have he := mul_le_mul_of_nonneg_right (moment_slots_short hs hr) hv
  unfold V at he h
  apply pure_head_cost
  push_cast
  apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ)+q+5 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right h (show 0 ≤ ((s:ℝ)+1)*(s+2) by positivity)]

end Patterns.Weighted.AxisFlow
