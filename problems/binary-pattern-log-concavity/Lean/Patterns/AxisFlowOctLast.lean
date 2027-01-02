import Patterns.AxisFlowOctSteps

/-!
# The two further shifts

The third and fourth estimates allow slot ratios
of three halves and three respectively.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem third_step (hp : 8 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    thirdWeight ((s:ℝ)+q) t*boxes p (s-2) q (t+2) ≤ ((t:ℝ)+3)*boxes p (s-3) q (t+3) := by
  have ha : (q:ℝ) ≤ 39/4*(6/39)*((s-2:ℕ):ℝ) := by
    linarith only [show 2*(q:ℝ) ≤ 3*((s-2:ℕ):ℝ) by exact_mod_cast (by omega : 2*q ≤ 3*(s-2))]
  have he := trade hp (by omega : 1 ≤ (s-2)) hq ha (t+2)
  rw [show (s-2)-1=s-3 by omega,Nat.cast_sub (by omega : 2 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold thirdWeight
  linarith only [he]

theorem fourth_step (hp : 8 ≤ p) (hs : 4 ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ s) (t : ℕ) :
    fourthWeight ((s:ℝ)+q) t*boxes p (s-3) q (t+3) ≤ ((t:ℝ)+4)*boxes p (s-4) q (t+4) := by
  have ha : (q:ℝ) ≤ 39/4*(12/39)*((s-3:ℕ):ℝ) := by
    linarith only [show (q:ℝ) ≤ 3*((s-3:ℕ):ℝ) by exact_mod_cast (by omega : q ≤ 3*(s-3))]
  have he := trade hp (by omega : 1 ≤ (s-3)) hq ha (t+3)
  rw [show (s-3)-1=s-4 by omega,Nat.cast_sub (by omega : 3 ≤ s),Nat.cast_add] at he
  push_cast at he
  unfold fourthWeight
  linarith only [he]

end EightNine

end Patterns.Weighted.AxisFlow
