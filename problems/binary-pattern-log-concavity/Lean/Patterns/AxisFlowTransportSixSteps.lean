import Patterns.AxisFlowTransportMoveTest

/-!
# Counting bounded parts from width six

Use the moment correction at the smallest width in the range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def sixA (X Y : ℝ) := (31*X+1)/32-9*Y/40
def sixB (X Y : ℝ) := (31*X+1)/32-1-9*(Y+1)/40
def sixC (X Y : ℝ) := (31*X+1)/32-2-27*(Y+2)/80

theorem six_first (hp : 6 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    sixA ((s:ℝ)+q) t*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have hp' : (6:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (q:ℝ)+1 ≤ s := by exact_mod_cast hr
  have ha : 9*(q:ℝ) ≤ 8*(9/40)*((p:ℝ)-1)*s := by
    linarith only [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α:=ℝ) s),hr']
  apply le_trans _ (bounded_trade (by omega) (by omega) hq ha t)
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  unfold sixA
  linarith only [hr']

end Patterns.Weighted.AxisFlow
