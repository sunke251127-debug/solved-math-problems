import Patterns.AxisFlowSurvive

/-!
# The last two slots and the boundary loss

The comparison at two slots has a square with a positive
sign. Only the first-slot boundary can subtract from it.
Two ways of controlling that term will be used below.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p : ℕ}

def lastDouble (p c n : ℕ) := (domino p ⊛ parts unitPart c) n

def penalty (m : Model Z) (p c n : ℕ) :=
  m.boundary * tiles m p c 1 n * (unitPart ⊛ domino p ⊛ parts unitPart c) n

theorem double_nn (p c n : ℕ) : 0 ≤ lastDouble p c n :=
  convolve_nn (domino_nn p) (free_nn _) _

theorem edge_before (m : Model Z) (p c : ℕ) :
    Precedes (tiles m p c 1) (domino p ⊛ parts unitPart c) := by
  rw [tiles,Avoid.edge]
  exact with_free (mix_left (step_domino _) (unit_domino _) m.hb) c

theorem last_forward (m : Model Z) (p c n : ℕ) :
    tiles m p c 2 n = ordinary m p c 1 n + m.z*lastDouble p c n := by
  change tiles m p c (0+2) n = _
  rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem double_front (m : Model Z) (p c n : ℕ) :
    (domino p ⊛ tiles m p c 1) n =
      (step p ⊛ domino p ⊛ parts unitPart c) n +
        m.boundary * (unitPart ⊛ domino p ⊛ parts unitPart c) n := by
  rw [tiles,Avoid.edge,Length.add_left,scale_product,Length.add_right,right_scale,
    Length.swap (domino p) (step p),Length.swap (domino p) unitPart,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem two_slots (h : RegularPairs p m.z) (c n : ℕ) :
    m.z*(m.z*lastDouble p c n^2-penalty m p c n) ≤ det m p c 1 n := by
  apply le_trans _ (first_step h c 0 n)
  have ht := peak (edge_before m p c) (step_kernel p).nn n
  apply mul_le_mul_of_nonneg_left _ m.hz
  change _ ≤ tiles m p c 2 n * lastDouble p c n -
    tiles m p c 1 n * (domino p ⊛ tiles m p c 1) n
  rw [last_forward,double_front,penalty,ordinary,lastDouble]
  linarith only [ht]

theorem plain_even (h : RegularPairs p m.z) (hb : m.boundary=0) (c b n : ℕ) :
    0 ≤ det m p c (1+2*b) n := by
  have hi := two_slots h (c+2*b) (n-b*p)
  rw [penalty,hb,zero_mul,zero_mul,sub_zero] at hi
  exact (mul_nonneg (sq_nonneg _) ((mul_nonneg m.hz
    (mul_nonneg m.hz (sq_nonneg _))).trans hi)).trans (descend_many h c b 1 n)

end Patterns.Weighted.AxisFlow
