import Patterns.AxisFlowRowDelta

/-!
# Convolving a signed sum of minors

The Cauchy–Binet expansion uses a common length range.
The zero at length zero permits padding a shorter range
with zeros.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem extended (F : Coeffs) (hg : Kernel G) (hij : i ≤ j) :
    (F ⊛ G) i = ∑ a ∈ range (j+1), F a*G (i-a) := by
  apply sum_subset (range_mono (by omega : i+1 ≤ j+1))
  intro a _ ha
  have hn := not_lt.mp (mt mem_range.mpr ha)
  rw [Nat.sub_eq_zero_of_le (by omega : i ≤ a),hg.zero,mul_zero]

def weight (G : Coeffs) (i j a b : ℕ) :=
  G (i-a)*G (j-b)-G (i-b)*G (j-a)

theorem wedge_sum (F H : Coeffs) (hg : Kernel G) (hij : i ≤ j) :
    (∑ a ∈ range (j+1), ∑ b ∈ range (j+1), wedge F H a b*weight G i j a b) =
    2*wedge (F ⊛ G) (H ⊛ G) i j := by
  let T (a b : ℕ) := F a*G (i-a)*(H b*G (j-b))-F a*G (j-a)*(H b*G (i-b))
  have he (a b : ℕ) : wedge F H a b*weight G i j a b = T a b + T b a := by
    unfold wedge weight T
    ring
  simp only [he,sum_add_distrib]
  rw [sum_comm (f:=fun a b => T b a),← two_mul,wedge,
    extended F hg hij,extended H hg hij]
  simp only [convolve,T,sum_sub_distrib,← mul_sum,← sum_mul]

theorem test_mul (ht : Condition s F) (hg : Kernel G) (hij : i ≤ j) (a b : ℕ) :
    0 ≤ test s F a b*weight G i j a b := by
  rcases le_total a b with he|he
  · exact mul_nonneg (ht _ _ he) (sub_nonneg.mpr (hg.translate he hij))
  rw [swap_test,show weight G i j a b = -weight G i j b a by unfold weight; ring,neg_mul_neg]
  exact mul_nonneg (ht _ _ he) (sub_nonneg.mpr (hg.translate he hij))

end RowNewton

end Patterns.Weighted.AxisFlow
