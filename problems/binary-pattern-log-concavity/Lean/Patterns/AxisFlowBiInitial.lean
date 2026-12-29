import Patterns.AxisFlowBiDescent

/-!
# The two starting length minors

The first two comparisons obey the full sign condition. At the
second score, the boundary row has interval support and precedes
the domino by linearity in its nonnegative weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

namespace Bi

variable {Z z w b : ℝ} {v : Model Z} {i j n p : ℕ} {A B F G S : Series}
  {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem initial_zero (v : Model Z) : tiles v 4 0 0=parts unitPart 0 := by rw [tiles]

theorem initial_one (v : Model Z) : tiles v 4 0 1=Avoid.edge 4 v.boundary := by
  rw [tiles,identity_right]

theorem initial_two (v : Model Z) : tiles v 4 0 2 =
    step 4 ⊛ tiles v 4 0 1+v.z • (domino 4 ⊛ tiles v 4 0 0) := by rw [tiles]

theorem good_zero (v : Model Z) : Good (scoreMinor v 0) := by
  rw [scoreMinor,initial_zero,initial_one]
  exact good_minor ((show Smooth (parts unitPart 0) from Or.inl rfl).extend
    (edge_kernel _ v.hb).nn)

theorem score_one (v : Model Z) : scoreMinor v 1 =
    alpha*diagonal (Avoid.edge 4 v.boundary)+
      scalar v.z*minor (Avoid.edge 4 v.boundary) (domino 4) := by
  rw [scoreMinor,initial_two,minor_recur,initial_one,initial_zero,identity_right]

theorem good_one (v : Model Z) : Good (scoreMinor v 1) := by
  have ha : Good alpha := by simpa only [pow_zero,mul_one] using strong_alpha 0
  have he : Precedes (Avoid.edge 4 v.boundary) (domino 4) :=
    mix_left (step_domino 4) (unit_domino 4) v.hb
  rw [score_one]
  exact (ha.mul (stable_diagonal (edge_kernel _ v.hb))).add
    ((good_minor he).scale v.hz)

end Bi

end Patterns.Weighted.AxisFlow
