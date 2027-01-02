import Patterns.AxisFlowBiStable

/-!
# Padding a rectangular coefficient sum to a square

Extending terms outside the rectangle by zero makes the two
orientations of an index pair live in the same finite sum.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def back (S : Series) (i j a b : ℕ) : ℝ :=
  if a ≤ i ∧ b ≤ j then entry S (i-a) (j-b) else 0

theorem pad_range (hi : i ≤ n) (f : ℕ → ℝ) :
    ∑ a ∈ range (n+1), (if a ≤ i then f a else 0) = ∑ a ∈ range (i+1), f a := by
  rw [← sum_filter,show {a ∈ range (n+1) | a ≤ i}=range (i+1) by
    ext a
    simp only [mem_filter,mem_range]
    omega]

theorem entry_square (F S : Series) (hi : i ≤ n) (hj : j ≤ n) :
    entry (F*S) i j = ∑ a ∈ range (n+1), ∑ b ∈ range (n+1),
      entry F a b*back S i j a b := by
  rw [entry_mul,← pad_range hi]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ≤ i
  · simp only [ha,if_true,back,true_and,mul_ite,mul_zero]
    exact (pad_range hj _).symm
  simp [back,ha]

structure Balanced (S : Series) : Prop where
  symm : ∀ i j, entry S i j = entry S j i
  nn : ∀ i j, 0 ≤ entry S i j
  inward : ∀ i j d, i ≤ j → entry S i (j+d) ≤ entry S (i+d) j

theorem Balanced.back_swap (hs : Balanced S) (i j a b : ℕ) :
    back S j i a b = back S i j b a := by
  simp only [back,and_comm]
  split
  · exact hs.symm _ _
  rfl

theorem Balanced.back_order (hs : Balanced S) (hi : i ≤ j) (ha : a ≤ b) :
    back S i j b a ≤ back S i j a b := by
  unfold back
  by_cases hb : b ≤ i
  · rw [if_pos (show b ≤ i ∧ a ≤ j by omega),if_pos (show a ≤ i ∧ b ≤ j by omega)]
    have he := hs.inward (i-b) (j-b) (b-a) (by omega)
    rwa [show j-b+(b-a)=j-a by omega,show i-b+(b-a)=i-a by omega] at he
  rw [if_neg (by omega : ¬(b ≤ i ∧ a ≤ j))]
  split
  · exact hs.nn _ _
  exact le_rfl

end Bi

end Patterns.Weighted.AxisFlow
