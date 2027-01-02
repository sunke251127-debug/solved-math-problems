import Patterns.AxisFlowPivotFifthEdge
import Patterns.AxisFlowTransportMoveEdge

/-!
# Growth in width at the two forward boundary lengths

The coefficient of order d−2+t grows at least as fast as
d squared for d at least four. This leaves a single width
to check.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem pivot_increment (hd : 4 ≤ d) (hs : 5 ≤ s) (ht : t ≤ 1) :
    ((d:ℝ)+1)^2*((s+d+t).choose (d-2+t):ℝ) ≤
      (d:ℝ)^2*((s+(d+1)+t).choose (d+1-2+t):ℝ) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (s+d+t) (d-2+t))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ d)] at he
  push_cast at he
  have ha : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hb : 5 ≤ (s:ℝ) := by exact_mod_cast hs
  have hc : ((d:ℝ)+1)^2*(d-2+t+1) ≤ (d:ℝ)^2*(s+d+t+1) := by
    have ht : (t:ℝ) ≤ 1 := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(d:ℝ)+1 by positivity),
      mul_nonneg (sub_nonneg.mpr (show 1 ≤ (d:ℝ) by linarith)) (Nat.cast_nonneg (α:=ℝ) d),ha]
  rw [show s+(d+1)+t=s+d+t+1 by omega,show d+1-2+t=d-2+t+1 by omega]
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)-2+t+1 by linarith [Nat.cast_nonneg (α:=ℝ) t])
  linarith only [mul_le_mul_of_nonneg_right hc
      (Nat.cast_nonneg (α:=ℝ) ((s+d+t).choose (d-2+t))),
    congrArg (fun x : ℝ => (d:ℝ)^2*x) he]

end Patterns.Weighted.AxisFlow
