import Patterns.AxisFlowTransportWindowTrade

/-!
# Comparing the two adjacent shares

A shift through one free order costs a factor of at most two
for the shares used by a forward pair.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_share_compare (hp : 1 ≤ p) (hs : 1 ≤ s) (l t : ℕ) :
    (s:ℝ)*windowShare p (s+1) l t ≤
      ((s:ℝ)+(l+1)+1)*windowShare p s l (t+1) := by
  have he := window_ramp_trade p (s-1) l t (p-1)
  rw [← window_ramp_mass hp,← window_ramp_mass hp,Nat.sub_add_cancel hs,
    Nat.cast_sub hs,Nat.cast_one,sub_add_cancel] at he
  have hh := (trade p s (l+1) t).2
  rw [Nat.cast_succ] at hh
  apply le_of_mul_le_mul_right _ (boxes_pos hp (s+1) (l+1) t)
  linarith only [he,mul_le_mul_of_nonneg_left hh (window_share_nn hp hs l (t+1))]

theorem window_share_half (hp : 1 ≤ p) (hs : 2 ≤ s) (hq : q+2 ≤ s) (t : ℕ) :
    windowShare p (s+1) (q-1) t ≤ 2*windowShare p s (q-1) (t+1) := by
  have hs' : 1 ≤ s := by omega
  have he : ((q-1:ℕ):ℝ)+1+1 ≤ s := by exact_mod_cast (by omega : q-1+1+1 ≤ s)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s by exact_mod_cast (by omega : 0 < s))
  linarith only [window_share_compare hp hs' (q-1) t,
    mul_le_mul_of_nonneg_right he (window_share_nn hp hs' (q-1) (t+1))]

end Patterns.Weighted.AxisFlow
