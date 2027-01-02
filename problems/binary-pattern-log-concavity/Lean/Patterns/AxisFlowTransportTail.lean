import Patterns.AxisFlowTransportReverseAll

/-!
# The coefficient sequence starting at a given length

Removing the first t coefficients commutes with a prefix sum up to one
constant sequence. This makes the binomial expansion a short recurrence.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def boxTail (p s q t : ℕ) : Coeffs := fun n => boxes p s q (t+n)

theorem box_tail_prefix (p s q t : ℕ) :
    boxTail p (s+1) q t = (boxes p (s+1) q t) • reservoir +
      prior (reservoir ⊛ boxTail p s q (t+1)) := by
  funext n
  simp only [boxTail,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases n with
  | zero => simp [prior,reservoir]
  | succ n =>
    rw [prior,boxes_sum,prefix_eval,prefix_eval,prefix_eval]
    rw [show t+n.succ+1=t+1+(n+1) by omega,sum_range_add]
    simp only [reservoir,mul_one,boxTail]

theorem tail_expand (p s q t l : ℕ) :
    hitPile (boxTail p (s+1) q t) l =
      (boxes p (s+1) q t) • boxes 1 (l+1) 0 +
        prior (hitPile (boxTail p s q (t+1)) (l+1)) := by
  rw [hitPile,box_tail_prefix,Length.add_left,hit_scale,prior_left,
    Length.assoc,← boxes_sum,← hitPile,pile_prefix]

theorem tail_pile_nn (p s q t l n : ℕ) : 0 ≤ hitPile (boxTail p s q t) l n := by
  unfold hitPile convolve
  exact sum_nonneg fun i _ => mul_nonneg (boxes_nn p s q (t+i)) (boxes_nn _ _ _ _)

end Patterns.Weighted.AxisFlow
