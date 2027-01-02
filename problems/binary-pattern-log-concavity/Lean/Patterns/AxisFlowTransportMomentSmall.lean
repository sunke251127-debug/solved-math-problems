import Patterns.AxisFlowTransportMomentHead

/-!
# A short-length product estimate

Apply the short square decomposition only after canceling the
common slot factor. The estimate uses the actual score in the
left multiplier and the free order on the right.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem moment_head_length (hp : 11 ≤ p) (hs : 4 ≤ s) (q : ℕ) (ht : t ≤ 13) :
    rateHead p s q t*((t:ℝ)+((p:ℝ)-2))*((t:ℝ)+((p:ℝ)-2)+1) ≤
      125/16*(((s:ℝ)+q-1)*(s+q))*((p:ℝ)-2)^2 := by
  have hh : 0 < (p:ℝ)-2 := by linarith only [show (11:ℝ) ≤ p by exact_mod_cast hp]
  have hu : 0 ≤ (s:ℝ)+q-1 := by
    linarith only [show (4:ℝ) ≤ s by exact_mod_cast hs,Nat.cast_nonneg (α:=ℝ) q]
  have he := mul_le_mul (moment_head hp hs q ht) (moment_length hp ht)
    (by positivity) (by positivity)
  linarith only [he]

theorem moment_small (hp : 11 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s)
    (hq : 1 ≤ q) (hr : q+1 ≤ k) (ht : t ≤ 13) :
    ((k:ℝ)+1)*(q+1)*(rateHead p s q t*((t:ℝ)+((p:ℝ)-2))*((t:ℝ)+((p:ℝ)-2)+1)) ≤
      15/16*prevRate p s q t*((s:ℝ)+1)*(s+2)*(t+1)*(t+2) := by
  let V := rateHead p s q t*((t:ℝ)+((p:ℝ)-2))*((t:ℝ)+((p:ℝ)-2)+1)
  have h : ((s:ℝ)+q+1)*V ≤
      15/16*((s:ℝ)+q+5)*((t:ℝ)+1)*(t+2)*prevRate p s q t := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (moment_head_length hp (hk.trans hs) q ht)
      (show 0 ≤ (s:ℝ)+q+1 by positivity),moment_short_floor hp (hk.trans hs) hq (hr.trans hs) ht]
  have hu : 0 ≤ (s:ℝ)+q-1 := by
    linarith only [show (4:ℝ) ≤ s by exact_mod_cast (hk.trans hs),Nat.cast_nonneg (α:=ℝ) q]
  have hh : 0 < (p:ℝ)-2 := by linarith only [show (11:ℝ) ≤ p by exact_mod_cast hp]
  have hv : 0 ≤ V := by unfold V rateHead; positivity
  have he := mul_le_mul_of_nonneg_right (moment_slots_short hs hr) hv
  unfold V at he h
  apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ)+q+5 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right h (show 0 ≤ ((s:ℝ)+1)*(s+2) by positivity)]

end Patterns.Weighted.AxisFlow
