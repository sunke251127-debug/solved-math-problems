import Patterns.AxisFlowTransportWindowMixed

/-!
# The increase of a level when two bounded parts are added

Each bounded part contributes its remaining share. Reserve
at most c times the ratio of the old count to the free order
for the loss over the block.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def windowGain (p s : ℕ) : ℝ := 2-windowCost p*s/((s:ℝ)-1)
def windowMargin (p s : ℕ) : ℝ := 2-windowCost p+windowGain p s/4

theorem window_level_gain (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 2 ≤ s) (hq : q+2 ≤ s)
    (hc : windowCost p*((q:ℝ)+2) ≤ (2-A)*((s:ℝ)-1)) (t : ℕ) :
    windowLevel p s q t+A*windowShare p s (q-1) t ≤
      windowLevel p s (q+2) (t+(p-2)) := by
  have hp' : 1 ≤ p := by omega
  have he := window_delay hp hu (by omega : 1 ≤ s-1)
    (by omega : q-1 ≤ q+2-1) t
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s),Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,
    show q+2-1=q+1 by omega] at he
  apply le_of_mul_le_mul_left _
    (show 0 < (s:ℝ)-1 by exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < s)))
  rw [windowLevel,windowLevel,Nat.cast_add]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (q:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_right hc (window_share_nn hp' (by omega : 1 ≤ s) (q-1) t)]

end Patterns.Weighted.AxisFlow
