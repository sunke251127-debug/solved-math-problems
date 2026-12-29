import Patterns.AxisFlowBiFirstPoly

/-!
# All powers of the first marked kernel

The triple of the kernel decomposes into sums and stable products.
Remove the scalar only at the level of real coefficients, where
positive scaling reflects the inequality.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem Run.of_three (h : Run (3*F)) : Run F := by
  intro m S hs i j hij
  have he := h m S hs i j hij
  rw [show 3*F*mixFactor^m*S =
    F*mixFactor^m*S+F*mixFactor^m*S+F*mixFactor^m*S by ring,
    entry_add,entry_add] at he
  linarith only [he]

theorem run_first : Run firstMark := by
  apply Run.of_three
  rw [first_split]
  exact (((run_markOne.mul stable_geometric).add
    (run_markTwo.mul (stable_geometric.pow 2))).add
      (run_markThree.mul (stable_geometric.pow 3))).add
        (run_minus.mul (stable_debtTwo.add (stable_debtThree.mul stable_geometric)))

theorem run_all : StrongRun alpha ∧ StrongRun beta ∧ Run firstMark ∧ Run secondMark :=
  ⟨strong_alpha,strong_beta,run_first,run_second⟩

end Bi

end Patterns.Weighted.AxisFlow
