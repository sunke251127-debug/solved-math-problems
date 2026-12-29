import Patterns.AxisFlowTransportPileReflect

/-!
# Total mass of the cubic correction

The lower half of the correction is a sum of cubic binomial coefficients.
Reflect the upper half and include the central term once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_half (d : ℕ) :
    ∑ i ∈ range d, hitWedge d i = ((d+3).choose 4:ℝ) := by
  have he (b : ℕ) :
      (∑ i ∈ range b, ((i+3).choose 3:ℝ)) = ((b+3).choose 4:ℝ) := by
    induction b with
    | zero => simp [Nat.choose_eq_zero_of_lt (by decide : 3 < 4)]
    | succ b ih =>
      rw [sum_range_succ,ih,show b+1+3=b+3+1 by omega,
        Nat.choose_succ_succ' (b+3) 3,Nat.cast_add,add_comm]
  rw [← he]
  apply sum_congr rfl
  intro i hi
  rw [hitWedge,if_pos (mem_range.mp hi).le]

theorem wedge_half_right (d : ℕ) :
    (∑ i ∈ range d, hitWedge d (d+1+i)) = ∑ i ∈ range d, hitWedge d i := by
  apply Eq.trans _ (sum_range_reflect (hitWedge d) d)
  apply sum_congr rfl
  intro i hi
  have hh := mem_range.mp hi
  rw [show d+1+i=2*d-(d-1-i) by omega,wedge_reflect_lower (by omega : d-1-i ≤ d)]

theorem wedge_mass (d : ℕ) :
    ∑ i ∈ range (2*d+1), hitWedge d i = ((d:ℝ)+2)^2*(((d:ℝ)+2)^2-1)/12 := by
  rw [show 2*d+1=d+1+d by omega,sum_range_add,wedge_half_right,
    sum_range_succ,wedge_half,hitWedge,if_pos le_rfl,hit_choose_step (d+3) 3,hit_cubic]
  push_cast
  ring

end Patterns.Weighted.AxisFlow
