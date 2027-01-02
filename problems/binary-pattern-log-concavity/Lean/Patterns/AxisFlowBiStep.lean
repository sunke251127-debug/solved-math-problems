import Patterns.AxisFlowBiOdd

/-!
# Two length rows satisfying the same odd bound

The capped pair has coefficient min(n-1,p), while the unrestricted
pair has coefficient n-1. Both obey the same comparison, including
at the lower endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem step_index (p i : ℕ) : step p i=((min (i-1) p:ℕ):ℝ) := by
  cases i with
  | zero => simp [(step_kernel p).zero]
  | succ i => rw [step_value,Nat.add_sub_cancel]

theorem rise_step (p : ℕ) : Rise (step p) := by
  refine ⟨(step_kernel p).nn,?_,?_⟩
  · simp [step_index]
  intro l
  rw [step_index,step_index]
  exact_mod_cast (show min (2*l+1-1) p ≤ 2*min (2*l-1) p by omega)

theorem rise_free : Rise (unitPart ⊛ unitPart) := by
  refine ⟨(unit_kernel.product unit_kernel).nn,?_,?_⟩
  · simp [free_pair]
  intro l
  rw [free_pair,free_pair]
  exact_mod_cast (show 2*l+1-1 ≤ 2*(2*l-1) by omega)

theorem strong_step (p : ℕ) : StrongRun (difference (step p)) := (rise_step p).strong

theorem strong_free : StrongRun (difference (unitPart ⊛ unitPart)) := rise_free.strong

end Bi

end Patterns.Weighted.AxisFlow
