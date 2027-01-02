import Patterns.AxisFlowPivotSixSteps

/-!
# Two final steps at width six

The last two coefficients may have fewer free slots than
bounded ones. Both ratios remain bounded even when the
initial number of free slots equals four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixMoment

theorem third_step (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    thirdWeight ((s:ℝ)+q) t*boxes 6 (s-2) q (t+2) ≤ ((t:ℝ)+3)*boxes 6 (s-3) q (t+3) := by
  have ha : 3*(q:ℝ) ≤ 20*(9/40)*((s-2:ℕ):ℝ) := by
    linarith only [show 2*(q:ℝ) ≤ 3*((s-2:ℕ):ℝ) by exact_mod_cast (by omega : 2*q ≤ 3*(s-2))]
  have he := trade (by omega : 1 ≤ (s-2)) hq ha (t+2)
  rw [show (s-2)-1=s-3 by omega,Nat.cast_sub (by omega : 2 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold thirdWeight
  linarith only [he]

theorem fourth_step (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    fourthWeight ((s:ℝ)+q) t*boxes 6 (s-3) q (t+3) ≤ ((t:ℝ)+4)*boxes 6 (s-4) q (t+4) := by
  have ha : 3*(q:ℝ) ≤ 20*(9/20)*((s-3:ℕ):ℝ) := by
    linarith only [show (q:ℝ) ≤ 3*((s-3:ℕ):ℝ) by exact_mod_cast (by omega : q ≤ 3*(s-3))]
  have he := trade (by omega : 1 ≤ (s-3)) hq ha (t+3)
  rw [show (s-3)-1=s-4 by omega,Nat.cast_sub (by omega : 3 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold fourthWeight
  linarith only [he]

end SixMoment

end Patterns.Weighted.AxisFlow
