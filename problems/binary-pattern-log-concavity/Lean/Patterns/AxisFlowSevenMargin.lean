import Patterns.AxisFlowSevenSigns

/-!
# From the polynomial sign to the payable ratio

The tested ratio is a quotient of two positive expressions.
The test uses five times the separation, so its coefficient
675 includes the square of the factor five.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem clear (hf : 0 < A) (hg : 0 < B) (hd : 0 < D) (ht : 0 ≤ x)
    (hr : sixNum x C E D ≤ R*sixDen x D)
    (hm : 0 ≤ margin X x (5*y) C E D A B) :
    27*(X+1)^2*(A/B-1)^2 ≤ 16*y^2*R*(A/B) := by
  have hp : 0 < sixDen x D := by unfold sixDen; positivity
  have hh : 27*(X+1)^2*(A-B)^2 ≤ 16*y^2*R*A*B := by
    apply le_of_mul_le_mul_right _ hp
    unfold margin at hm
    linarith only [hm,mul_le_mul_of_nonneg_left hr (show 0 ≤ A*B*y^2 by positivity)]
  field_simp
  linarith only [hh]

theorem six (s q t : ℕ) :
    6*boxes 7 s q t+5*boxes 7 s q (t+1)+4*boxes 7 s q (t+2)+
      3*boxes 7 s q (t+3)+2*boxes 7 s q (t+4)+boxes 7 s q (t+5) ≤
        prevRate 7 s q t*boxes 7 s q t := by
  rw [prev_rate_mul (by decide : 1 ≤ 7)]
  refine le_trans (le_of_eq ?_) (tail_two (by decide : 5 < 7) s q t)
  norm_num [hitPile,boxTail,convolve,sum_range_succ,boxes,Nat.choose]
  ring

end Seven

end Patterns.Weighted.AxisFlow
