import Patterns.AxisFlowBiMarked

/-!
# Stability of the first boundary multiplier

On the positive quadrant the coefficient is a sum of two capped
lengths. Moving toward the middle does not decrease that sum.
The value on either coordinate axis is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem entry_markStep (i j : ℕ) :
    entry markStep i j = unitPart i*step 4 j+step 4 i*unitPart j := by
  rw [markStep,mul_comm (up unitPart),entry_add,entry_axes,entry_axes]

theorem markStep_nn (i j : ℕ) : 0 ≤ entry markStep i j := by
  rw [entry_markStep]
  exact add_nonneg (mul_nonneg (unit_kernel.nn _) ((step_kernel 4).nn _))
    (mul_nonneg ((step_kernel 4).nn _) (unit_kernel.nn _))

theorem entry_markStep_pos (hi : 0 < i) (hj : 0 < j) :
    entry markStep i j = ((min (j-1) 4:ℕ):ℝ)+((min (i-1) 4:ℕ):ℝ) := by
  rw [entry_markStep,step_index,step_index]
  simp [unitPart,hi.ne',hj.ne']

theorem stable_markStep : Stable markStep := by
  apply Balanced.stable
  refine ⟨?_,markStep_nn,?_⟩
  · intro i j
    rw [entry_markStep,entry_markStep]
    ring
  intro i j d hij
  by_cases h : i=0
  · subst i
    have hz : entry markStep 0 (j+d)=0 := by
      simp [entry_markStep,unitPart,(step_kernel 4).zero]
    rw [hz]
    exact markStep_nn _ _
  rw [entry_markStep_pos (by omega : 0 < i) (by omega : 0 < j+d),
    entry_markStep_pos (by omega : 0 < i+d) (by omega : 0 < j)]
  exact_mod_cast (show min (j+d-1) 4+min (i-1) 4 ≤ min (j-1) 4+min (i+d-1) 4 by omega)

theorem run_marked_step : Run (alpha*markStep) := strong_alpha.weak.mul stable_markStep

end Bi

end Patterns.Weighted.AxisFlow
