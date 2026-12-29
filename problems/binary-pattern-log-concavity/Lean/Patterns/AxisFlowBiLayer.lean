import Patterns.AxisFlowBiFree

/-!
# The complete homogeneous layers

Every coefficient on a layer of fixed total degree is one.
The difference of two pure powers extracts one interval of exponents.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def together : Series := xx+yy

def joint : Series := xx*yy

def jump : Series := xx^2+yy^2

def delta (r : ℕ) : Series := yy^r-xx^r

def layer (r : ℕ) : Series := ∑ a ∈ range (r+1), xx^a*yy^(r-a)

theorem entry_layer (r i j : ℕ) :
    entry (layer r) i j = if i+j=r then 1 else 0 := by
  rw [layer,entry_sum]
  by_cases he : i+j=r
  · rw [if_pos he,sum_eq_single_of_mem i (mem_range.mpr (by omega : i < r+1))]
    · rw [entry_monomial,if_pos (show i=i ∧ j=r-i by omega)]
    intro a _ ha
    rw [entry_monomial,if_neg (show ¬(i=a ∧ j=r-a) by omega)]
  rw [if_neg he]
  apply sum_eq_zero
  intro a ha
  have hn := mem_range.mp ha
  rw [entry_monomial,if_neg (show ¬(i=a ∧ j=r-a) by omega)]

theorem stable_layer (r : ℕ) : Stable (layer r) := by
  apply Balanced.stable
  constructor
  · intro i j
    rw [entry_layer,entry_layer,Nat.add_comm i j]
  · intro i j
    rw [entry_layer]
    split <;> norm_num
  intro i j d _
  rw [entry_layer,entry_layer,show i+(j+d)=i+d+j by omega] <;> exact le_rfl

theorem layer_zero : layer 0=1 := by simp [layer]

theorem layer_one : layer 1=together := by
  rw [layer,sum_range_succ,sum_range_succ,sum_range_zero]
  simp [together,add_comm]

theorem stable_together : Stable together := layer_one ▸ stable_layer 1

end Bi

end Patterns.Weighted.AxisFlow
