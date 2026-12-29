import Patterns.AxisFlowPivotFiveWeights

/-!
# Three moment inequalities at width five

The spare free order covers all unused slots in the first two
moments and two thirds of the slots in the last one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

def firstWeight (X Y : ℝ) := X-1/5*Y
def secondWeight (X Y : ℝ) := X-1-1/5*(Y+1)
def thirdWeight (X Y : ℝ) := X-2-3/10*(Y+2)

theorem first_step (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    firstWeight ((s:ℝ)+q) t*boxes 5 s q t ≤ ((t:ℝ)+1)*boxes 5 (s-1) q (t+1) := by
  have ha : (q:ℝ) ≤ 5*(1/5)*(s:ℝ) := by
    linarith only [show (q:ℝ) ≤ s by exact_mod_cast (by omega : q ≤ s)]
  have he := trade (by omega : 1 ≤ s) hq ha t
  unfold firstWeight
  linarith only [he]

theorem second_step (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    secondWeight ((s:ℝ)+q) t*boxes 5 (s-1) q (t+1) ≤ ((t:ℝ)+2)*boxes 5 (s-2) q (t+2) := by
  have ha : (q:ℝ) ≤ 5*(1/5)*((s-1:ℕ):ℝ) := by
    linarith only [show (q:ℝ) ≤ ((s-1:ℕ):ℝ) by exact_mod_cast (by omega : q ≤ (s-1))]
  have he := trade (by omega : 1 ≤ (s-1)) hq ha (t+1)
  rw [show (s-1)-1=s-2 by omega,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold secondWeight
  linarith only [he]

theorem third_step (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    thirdWeight ((s:ℝ)+q) t*boxes 5 (s-2) q (t+2) ≤ ((t:ℝ)+3)*boxes 5 (s-3) q (t+3) := by
  have ha : (q:ℝ) ≤ 5*(3/10)*((s-2:ℕ):ℝ) := by
    linarith only [show 2*(q:ℝ) ≤ 3*((s-2:ℕ):ℝ) by exact_mod_cast (by omega : 2*q ≤ 3*(s-2))]
  have he := trade (by omega : 1 ≤ (s-2)) hq ha (t+2)
  rw [show (s-2)-1=s-3 by omega,Nat.cast_sub (by omega : 2 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold thirdWeight
  linarith only [he]

end FiveMoment

end Patterns.Weighted.AxisFlow
