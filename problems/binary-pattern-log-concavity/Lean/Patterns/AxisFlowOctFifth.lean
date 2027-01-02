import Patterns.AxisFlowOctLast

/-!
# An extra term when four free shifts are available

Monotonicity of the box count also covers the last
term when all free shifts have already been used.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem monotone_tail (p s q t l n : ℕ) :
    ((l+1+n).choose (l+1):ℝ)*boxes p s q t ≤ hitPile (boxTail p s q t) l n := by
  rw [mul_comm]
  change boxes p s q t * boxes 1 (l+1) 0 n ≤ _
  rw [boxes_sum 1 l 0,convolve,mul_sum,hitPile,convolve]
  apply sum_le_sum
  intro i _
  rw [reservoir,one_mul]
  exact mul_le_mul_of_nonneg_right (boxes_increasing p s q (show t ≤ t+i by omega))
    (boxes_nn _ _ _ _)

theorem five (p s q t d : ℕ) :
    ((d+6).choose 2:ℝ)*boxes p (s+4) q t+
    ((d+6).choose 3:ℝ)*boxes p (s+3) q (t+1)+
    ((d+6).choose 4:ℝ)*boxes p (s+2) q (t+2)+
    ((d+6).choose 5:ℝ)*boxes p (s+1) q (t+3)+
    ((d+6).choose 6:ℝ)*boxes p s q (t+4) ≤
      hitPile (boxTail p (s+4) q t) 1 (d+4) := by
  rw [tail_succ p (s+3) q t 1 (d+3),tail_succ p (s+2) q (t+1) 2 (d+2),
    tail_succ p (s+1) q (t+2) 3 (d+1),tail_succ p s q (t+3) 4 d,
    show 1+1+(d+4)=d+6 by omega,show 2+1+(d+3)=d+6 by omega,
    show 3+1+(d+2)=d+6 by omega,show 4+1+(d+1)=d+6 by omega]
  have hh := monotone_tail p s q (t+4) 5 d
  rw [show 5+1+d=d+6 by omega] at hh
  linarith! only [hh]

end EightNine

end Patterns.Weighted.AxisFlow
