import Patterns.AxisFlowBiGeometric

/-!
# A stable tail with a short numerator

Removing the three lowest complete layers leaves a constant on each
remaining layer. Its numerator will occur in the cross product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem layer_two : layer 2 = xx^2+xx*yy+yy^2 := by
  rw [layer,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  norm_num <;> ring

theorem layer_three : layer 3 = xx^3+xx^2*yy+xx*yy^2+yy^3 := by
  rw [layer,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  norm_num <;> ring

theorem layer_four : layer 4 = xx^4+xx^3*yy+xx^2*yy^2+xx*yy^3+yy^4 := by
  rw [layer,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
  norm_num <;> ring

def tailThree : Series := geometric-layer 0-layer 1-layer 2

theorem entry_tailThree (i j : ℕ) :
    entry tailThree i j=if 3 ≤ i+j then 1 else 0 := by
  simp only [tailThree,entry_sub,entry_geometric,entry_layer]
  split_ifs <;> first | omega | norm_num

theorem stable_tailThree : Stable tailThree := by
  apply Balanced.stable
  constructor
  · intro i j
    rw [entry_tailThree,entry_tailThree,Nat.add_comm i j]
  · intro i j
    rw [entry_tailThree]
    split <;> norm_num
  intro i j d _
  rw [entry_tailThree,entry_tailThree,show i+(j+d)=i+d+j by omega] <;> exact le_rfl

theorem tailThree_num : tailThree*denom=layer 3-joint*layer 2 := by
  rw [tailThree,sub_mul,sub_mul,sub_mul,geometric_denom,layer_zero,layer_one,
    layer_two,layer_three,together,joint,denom]
  ring

theorem tailThree_form : tailThree=(layer 3-joint*layer 2)*geometric := by
  rw [← tailThree_num,mul_assoc,denom_geometric,mul_one]

end Bi

end Patterns.Weighted.AxisFlow
