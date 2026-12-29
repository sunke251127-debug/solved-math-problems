import Patterns.AxisFlowOctCost

/-!
# A single discount up to displacement seven

The cubic estimate for the placement ratio uses a common
multiplier on the whole displacement range from one to seven.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace EightNine

theorem penalty_base (hk : 0 < X) (hd : 1 ≤ D) (ht : 0 ≤ x) :
    19*X+28*x+5*D+42 ≤
      (X+D)*(19+56*((x+1)*(x+2)/(X*(2*x+D+3)))) := by
  obtain ⟨u,hu,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ D=1+u := ⟨D-1,by linarith,by ring⟩
  rw [he]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem penalty (hh : 1 ≤ L) (hl : L ≤ 7) (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x) :
    20*(L*X)*multiplier X x ≤
      (L*X+L*Y)*(19+56*((x+1)*(x+2)/(L*X*(2*x+L*Y+3)))) := by
  have hy : L ≤ L*Y := le_mul_of_one_le_right (by linarith) hd
  apply le_trans _ (penalty_base (mul_pos (by linarith : 0 < L) hq) (hh.trans hy) ht)
  unfold multiplier
  have h := mul_le_mul_of_nonneg_right hl ht
  field_simp
  linarith only [h,hl,hy]

def ahead (L Q T D : ℝ) := (Q/(Q+D))*moveFactor T (L*D)

theorem ahead_eq (hh : 1 ≤ L) (hq : 0 < X) (hd : 1 ≤ Y) (ht : 0 ≤ x) :
    ahead L X x Y = L*X*((x+L*Y+1)*(x+L*Y+2))/((L*X+L*Y)*((x+1)*(x+2))) := by
  have h : 0 < Y := by linarith
  have h' : 0 < L := by linarith
  unfold ahead moveFactor
  field_simp

end EightNine

end Patterns.Weighted.AxisFlow
