import Patterns.AxisFlowTransportTake

/-!
# The first five terms of the length expansion

The sum of the free index in the prefix kernel and the length index
stays constant. Thus each exposed coefficient has the same upper argument.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem tail_succ (p s q t l n : ℕ) :
    hitPile (boxTail p (s+1) q t) l (n+1) =
      ((l+1+(n+1)).choose (l+1):ℝ)*boxes p (s+1) q t+
        hitPile (boxTail p s q (t+1)) (l+1) n := by
  rw [tail_expand,Pi.add_apply,Pi.smul_apply,smul_eq_mul,prior,mul_comm] <;> rfl

theorem triangle_low (p s q t l n : ℕ) :
    ((l+1+n).choose (l+1):ℝ)*boxes p (s+1) q t ≤ hitPile (boxTail p (s+1) q t) l n := by
  rw [tail_expand,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  apply le_add_of_nonneg_right
  cases n with
  | zero => exact le_rfl
  | succ n => exact tail_pile_nn _ _ _ _ _ n

theorem triangle_five (p s q t d : ℕ) :
    ((d+6).choose 2:ℝ)*boxes p (s+5) q t+
    ((d+6).choose 3:ℝ)*boxes p (s+4) q (t+1)+
    ((d+6).choose 4:ℝ)*boxes p (s+3) q (t+2)+
    ((d+6).choose 5:ℝ)*boxes p (s+2) q (t+3)+
    ((d+6).choose 6:ℝ)*boxes p (s+1) q (t+4) ≤
      hitPile (boxTail p (s+5) q t) 1 (d+4) := by
  rw [tail_succ p (s+4) q t 1 (d+3),tail_succ p (s+3) q (t+1) 2 (d+2),
    tail_succ p (s+2) q (t+2) 3 (d+1),tail_succ p (s+1) q (t+3) 4 d,
    show 1+1+(d+4)=d+6 by omega,show 2+1+(d+3)=d+6 by omega,
    show 3+1+(d+2)=d+6 by omega,show 4+1+(d+1)=d+6 by omega]
  have hh := triangle_low p s q (t+4) 5 d
  rw [show 5+1+d=d+6 by omega] at hh
  linarith! only [hh]

end Patterns.Weighted.AxisFlow
