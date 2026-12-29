import Patterns.AxisFlowTransportTenFirst

/-!
# Endpoint corrections from width nine

The three losses are 9/64, 9/64 and 27/128 times the shifted length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def nineA (X Y : ℝ) := (31*X+1)/32-9*Y/64
def nineB (X Y : ℝ) := (31*X+1)/32-1-9*(Y+1)/64
def nineC (X Y : ℝ) := (31*X+1)/32-2-27*(Y+2)/128

theorem nine_first (hp : 9 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    nineA ((s:ℝ)+q) t*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have hp' : (9:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(9/64)*((p:ℝ)-1)*s := by
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) s),hr']
  apply le_trans _ (bounded_trade (by omega) (by omega) hq ha t)
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  unfold nineA
  linarith only [hr']

end Patterns.Weighted.AxisFlow
