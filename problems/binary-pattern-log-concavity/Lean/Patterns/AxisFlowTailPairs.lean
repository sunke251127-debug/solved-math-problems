import Patterns.AxisFlowLooseFourAll
import Patterns.AxisFlowShortSlots

/-!
# Quadratic decay of the pair penalty

Two slots obey the same crude loss as one slot,
since the penalty is bounded by the square of
the ordinary contribution. No extra factor
depending on the width is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p c n j b i k : ℕ}

theorem weak_two (h : RegularPairs p m.z) (hp : 2 ≤ p) (c n : ℕ) :
    -(m.z*ordinary m p c 1 n^2) ≤ det m p c 1 n := by
  apply le_trans _ (two_slots h c n)
  linarith only [mul_le_mul_of_nonneg_left (limited hp m c n) m.hz,
    mul_nonneg (sq_nonneg m.z) (sq_nonneg (lastDouble p c n))]

theorem weak_many (hp : 2 ≤ p) (h : RegularPairs p m.z) (hj : j ≤ 1) (c b n : ℕ) :
    -(m.z*tiles m p c (j+1+2*b) n^2) ≤
      ((b:ℝ)+1)^2*det m p c (j+2*b) n := by
  have hl : -(m.z*ordinary m p (c+2*b) j (n-b*p)^2) ≤
      det m p (c+2*b) j (n-b*p) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact one_slot h hp _ _
    exact weak_two h hp _ _
  have hh := (mul_le_mul_of_nonneg_left hl (sq_nonneg (m.z^b))).trans (descend_many h c b j n)
  have he := ordinary_lower m p c b j n
  have hn : 0 ≤ m.z^b*((b:ℝ)+1)*ordinary m p (c+2*b) j (n-b*p) :=
    mul_nonneg (mul_nonneg (pow_nonneg m.hz b) (by positivity)) (ordinary_nn _ _ _ _ _)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 2) m.hz,
    mul_le_mul_of_nonneg_left hh (sq_nonneg ((b:ℝ)+1))]

end Patterns.Weighted.AxisFlow
