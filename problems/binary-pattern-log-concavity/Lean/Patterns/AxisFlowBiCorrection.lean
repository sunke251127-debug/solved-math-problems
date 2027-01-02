import Patterns.AxisFlowBiEdge

/-!
# Repairing the central pair of an odd layer

Only the sum of the two innermost entries is needed in addition to
positivity away from the center. The correction remains valid after
common stable multiplication.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem weak_of_pair (a : ℕ) (hf : Skew F)
    (h : ∀ i j, i < j → ¬(i=a+1 ∧ j=a+2) → 0 ≤ entry F i j)
    (hp : 0 ≤ entry F a (a+3)+entry F (a+1) (a+2)) : Weak F := by
  let x := max 0 (-entry F (a+1) (a+2))
  have hx : 0 ≤ x := le_max_left _ _
  have hl : -entry F (a+1) (a+2) ≤ x := le_max_right _ _
  have hu : x ≤ entry F a (a+3) :=
    max_le (h a (a+3) (by omega) (by omega)) (by linarith only [hp])
  have hg : Good (F-scalar x*edge a) := by
    refine ⟨hf.sub ((skew_edge a).scale x),?_⟩
    intro i j hij
    rw [entry_sub,entry_scale,entry_edge a hij]
    by_cases ho : i=a ∧ j=a+3
    · obtain ⟨rfl,rfl⟩ := ho
      rw [if_pos (by omega),if_neg (by omega)]
      linarith only [hu]
    by_cases hi : i=a+1 ∧ j=a+2
    · rw [if_neg ho,if_pos hi,hi.1,hi.2]
      linarith only [hl]
    rw [if_neg ho,if_neg hi,sub_zero,mul_zero,sub_zero]
    exact h i j hij hi
  have he := hg.weak.add (Weak.left (Stable.const hx) (weak_shift_edge a))
  rwa [sub_add_cancel] at he

theorem weak_of_layer (a : ℕ) (hf : Skew F) {f : ℕ → ℝ}
    (he : ∀ i j, entry F i j=if i+j=2*a+3 then f i else 0)
    (h : ∀ i, i ≤ a → 0 ≤ f i) (hp : 0 ≤ f a+f (a+1)) : Weak F := by
  apply weak_of_pair a hf
  · intro i j hij hne
    rw [he]
    split
    · exact h i (by omega)
    exact le_rfl
  rwa [he,he,if_pos (by omega),if_pos (by omega)]

end Bi

end Patterns.Weighted.AxisFlow
