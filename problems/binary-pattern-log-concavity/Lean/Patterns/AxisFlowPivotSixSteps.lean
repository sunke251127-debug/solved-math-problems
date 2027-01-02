import Patterns.AxisFlowPivotSixWeights

/-!
# Four moment comparisons at width six

The successive ratios of bounded to free slots are at most
one, one, three halves and three. Keep all four different
constants in the estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

def firstWeight (X Y : ℝ) := X-3/20*Y
def secondWeight (X Y : ℝ) := X-1-3/20*(Y+1)
def thirdWeight (X Y : ℝ) := X-2-9/40*(Y+2)
def fourthWeight (X Y : ℝ) := X-3-9/20*(Y+3)

theorem first_step (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    firstWeight ((s:ℝ)+q) t*boxes 6 s q t ≤ ((t:ℝ)+1)*boxes 6 (s-1) q (t+1) := by
  have ha : 3*(q:ℝ) ≤ 20*(3/20)*(s:ℝ) := by
    linarith only [show (q:ℝ) ≤ s by exact_mod_cast (by omega : q ≤ s)]
  have he := trade (by omega : 1 ≤ s) hq ha t
  unfold firstWeight
  linarith only [he]

theorem second_step (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    secondWeight ((s:ℝ)+q) t*boxes 6 (s-1) q (t+1) ≤ ((t:ℝ)+2)*boxes 6 (s-2) q (t+2) := by
  have ha : 3*(q:ℝ) ≤ 20*(3/20)*((s-1:ℕ):ℝ) := by
    linarith only [show (q:ℝ) ≤ ((s-1:ℕ):ℝ) by exact_mod_cast (by omega : q ≤ (s-1))]
  have he := trade (by omega : 1 ≤ (s-1)) hq ha (t+1)
  rw [show (s-1)-1=s-2 by omega,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold secondWeight
  linarith only [he]

end SixMoment

end Patterns.Weighted.AxisFlow
