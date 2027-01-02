import Patterns.AxisFlowTransportWindowGains

/-!
# The gain at each of two consecutive levels

At the upper level the new bounded count is at most s, so its
loss costs only the window constant.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_first_gain (hp : 5 ≤ p) (hu : p ≤ 8)
    (hs : 4 ≤ s) (hq : q+2 ≤ s) (t : ℕ) :
    windowLevel p s q (t+1)+windowGain p s*windowShare p s (q-1) (t+1) ≤
      windowLevel p s (q+2) (t+(p-2)+1) := by
  rw [show t+(p-2)+1=t+1+(p-2) by omega]
  apply window_level_gain hp hu (by omega) hq
  have hs' : 0 < (s:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < s))
  rw [windowGain,sub_sub_cancel,div_mul_cancel₀ _ hs'.ne']
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (window_cost_pos p).le

theorem window_second_gain (hp : 5 ≤ p) (hu : p ≤ 8)
    (hs : 4 ≤ s) (hq : q+2 ≤ s) (t : ℕ) :
    windowLevel p (s+1) q t+(2-windowCost p)*windowShare p (s+1) (q-1) t ≤
      windowLevel p (s+1) (q+2) (t+(p-2)) := by
  apply window_level_gain hp hu (by omega) (by omega)
  rw [Nat.cast_succ,sub_sub_cancel,add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (window_cost_pos p).le

end Patterns.Weighted.AxisFlow
