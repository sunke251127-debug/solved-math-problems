import Patterns.AxisFlowRowAdjacent

/-!
# The adjacent comparison for a single tile

The linear part has a triangular prefix sum. Beyond
the cap the coefficient is constant and the prefix
sum drops out of the inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem ordinary_mono (p : ℕ) : Monotone (Avoid.step p) := by
  intro i j hij
  cases i with
  | zero => rw [(step_kernel _).zero]; exact (step_kernel _).nn _
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [step_value,step_value]
      exact Nat.cast_le.mpr (by omega)

theorem triangular (hi : i ≤ p) :
    2*(unitPart ⊛ Avoid.step p) (i+1)=(i:ℝ)*((i:ℝ)-1) := by
  induction i with
  | zero => simp [← prefix_formula,(step_kernel _).zero]
  | succ i ih =>
    rw [unit_step,step_value,min_eq_left (by omega),Nat.cast_succ]
    linarith only [ih (by omega)]

theorem single_adjacent (p : ℕ) : Adjacent 2 (Avoid.step p) := by
  intro i hi
  have ha := ordinary_mono p (Nat.sub_le i 1)
  have hb := (step_kernel p).nn (i+1)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add ha (le_refl (Avoid.step p i))) hb)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
  rw [unit_step,show 1+t=t+1 by omega,step_value,step_value]
  rcases le_or_gt (t+1) p with ht|ht
  · rw [min_eq_left ht,min_eq_left (show t ≤ p by omega)]
    have he := triangular (show t ≤ p by omega)
    push_cast
    linarith only [he]
  rw [min_eq_right (show p ≤ t+1 by omega),min_eq_right (show p ≤ t by omega)]
  push_cast
  linarith only [sq_nonneg (p:ℝ)]

theorem single_condition (p : ℕ) : Condition 2 (Avoid.step p) :=
  (single_adjacent p).condition (step_kernel p) (ordinary_mono p) (by simpa using step_value p 0)

end RowNewton

end Patterns.Weighted.AxisFlow
