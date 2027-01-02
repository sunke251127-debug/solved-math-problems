import Patterns.AxisFlowBiRun

/-!
# A single possible negative entry

A shifted quadratic times the first difference has opposite unit
coefficients at the last two positions above the diagonal. This is
exactly the correction needed when their sum is nonnegative.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def edge (a : ℕ) : Series := jump*delta 1*joint^a

theorem edge_split (a : ℕ) :
    edge a=delta 3*joint^a-delta 1*joint^(a+1) := by
  rw [edge,pow_succ]
  simp only [jump,delta,joint]
  ring

theorem weak_shift_edge (a : ℕ) : Weak (edge a) :=
  weak_edge.mul (stable_joint.pow a)

theorem skew_edge (a : ℕ) : Skew (edge a) := by
  rw [edge_split]
  exact Skew.sub ((good_delta 3).mul (stable_joint.pow a)).skew
    ((good_delta 1).mul (stable_joint.pow _)).skew

theorem entry_offset (d a : ℕ) (hij : i < j) :
    entry (delta d*joint^a) i j = if i=a ∧ j=a+d then 1 else 0 := by
  rw [mul_comm,entry_joint_mul]
  by_cases h : a ≤ i
  · rw [if_pos (show a ≤ i ∧ a ≤ j by omega),entry_delta,
      if_neg (show ¬(i-a=d ∧ j-a=0) by omega),sub_zero]
    split_ifs <;> first | rfl | omega
  rw [if_neg (by omega : ¬(a ≤ i ∧ a ≤ j)),if_neg (by omega : ¬(i=a ∧ j=a+d))]

theorem entry_edge (a : ℕ) (hij : i < j) :
    entry (edge a) i j =
      (if i=a ∧ j=a+3 then 1 else 0)-(if i=a+1 ∧ j=a+2 then 1 else 0) := by
  rw [edge_split,entry_sub,entry_offset _ _ hij,entry_offset _ _ hij]

theorem Skew.scale (hf : Skew F) (x : ℝ) : Skew (scalar x*F) := by
  intro i j
  rw [entry_scale,entry_scale,hf i j,mul_neg]

end Bi

end Patterns.Weighted.AxisFlow
