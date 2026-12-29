import Patterns.AxisFlowBiLayer

/-!
# Diagonal shifts and pure-power differences

Multiplying by xy translates both indices together. A difference
of pure powers is nonnegative on the side of the larger second index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem entry_joint (i j : ℕ) :
    entry joint i j = if i=1 ∧ j=1 then 1 else 0 := by
  simpa only [pow_one,joint] using entry_monomial 1 1 i j

theorem stable_joint : Stable joint := by
  apply Balanced.stable
  constructor
  · intro i j
    rw [entry_joint,entry_joint,and_comm]
  · intro i j
    rw [entry_joint]
    split <;> norm_num
  intro i j d hij
  rw [entry_joint,entry_joint]
  split_ifs <;> first | omega | norm_num

theorem entry_delta (r i j : ℕ) :
    entry (delta r) i j = (if i=0 ∧ j=r then 1 else 0)-(if i=r ∧ j=0 then 1 else 0) := by
  have he := entry_monomial 0 r i j
  have hf := entry_monomial r 0 i j
  rw [pow_zero,one_mul] at he
  rw [pow_zero,mul_one] at hf
  rw [delta,entry_sub,he,hf]

theorem good_delta (r : ℕ) : Good (delta r) := by
  constructor
  · intro i j
    rw [entry_delta,entry_delta,and_comm (j=0),and_comm (j=r)]
    ring
  intro i j hij
  rw [entry_delta,if_neg (show ¬(i=r ∧ j=0) by omega),sub_zero]
  split <;> norm_num

theorem entry_joint_mul (F : Series) (r i j : ℕ) :
    entry (joint^r*F) i j = if r ≤ i ∧ r ≤ j then entry F (i-r) (j-r) else 0 := by
  rw [joint,mul_pow,mul_assoc,entry_x]
  simp only [entry_y]
  split_ifs <;> first | rfl | omega

end Bi

end Patterns.Weighted.AxisFlow
