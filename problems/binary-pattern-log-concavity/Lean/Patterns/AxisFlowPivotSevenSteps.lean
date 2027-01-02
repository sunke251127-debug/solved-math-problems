import Patterns.AxisFlowPivotEndpoint

/-!
# Three moment bounds with no additive loss

Apply the endpoint estimate before each shift. The third
step uses the exact bound three halves on the ratio of
bounded slots to free slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SevenMoment

def firstWeight (X Y : ℝ) := X-Y/8
def nextWeight (X Y : ℝ) := X-1-(Y+1)/8
def lastWeight (X Y : ℝ) := X-2-3*(Y+2)/16

theorem first_step (hp : 7 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    firstWeight ((s:ℝ)+q) t*boxes p s q t ≤ ((t:ℝ)+1)*boxes p (s-1) q (t+1) := by
  have ha : (q:ℝ) ≤ 8*(1/8)*(s:ℝ) := by
    linarith only [show (q:ℝ)+1 ≤ s by exact_mod_cast hr]
  unfold firstWeight
  linarith only [trade hp (by omega) hq ha t]

theorem next_step (hp : 7 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    nextWeight ((s:ℝ)+q) t*boxes p (s-1) q (t+1) ≤ ((t:ℝ)+2)*boxes p (s-2) q (t+2) := by
  have ha : (q:ℝ) ≤ 8*(1/8)*((s-1:ℕ):ℝ) := by
    linarith only [show (q:ℝ) ≤ ((s-1:ℕ):ℝ) by exact_mod_cast (by omega : q ≤ s-1)]
  have he := trade hp (by omega : 1 ≤ s-1) hq ha (t+1)
  rw [show s-1-1=s-2 by omega,Nat.cast_succ,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at he
  unfold nextWeight
  linarith only [he]

theorem last_step (hp : 7 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    lastWeight ((s:ℝ)+q) t*boxes p (s-2) q (t+2) ≤ ((t:ℝ)+3)*boxes p (s-3) q (t+3) := by
  have ha : (q:ℝ) ≤ 8*(3/16)*((s-2:ℕ):ℝ) := by
    linarith only [show 2*(q:ℝ) ≤ 3*((s-2:ℕ):ℝ) by exact_mod_cast (by omega : 2*q ≤ 3*(s-2))]
  have he := trade hp (by omega : 1 ≤ s-2) hq ha (t+2)
  rw [show s-2-1=s-3 by omega,Nat.cast_sub (by omega : 2 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold lastWeight
  linarith only [he]

end SevenMoment

end Patterns.Weighted.AxisFlow
