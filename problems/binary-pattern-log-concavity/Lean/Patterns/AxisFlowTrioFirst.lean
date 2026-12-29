import Patterns.AxisFlowTipRemaining

/-!
# Extra multiplicity at width three

The first two possible positions in the left ordinary
step contribute one more copy of the middle term and
two more copies of the last term. All discarded terms
have nonnegative coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

theorem first_terms (m : Model Z) (n s i : ℕ) :
    m.z^i*((i:ℝ)+1)*(shifted n s (3*i+2)+2*shifted n s (3*i+3)) ≤
      row m 3 s n (2*i+2) 0 := by
  have h₁ := odd_terms m s n i 1
  have h₂ := odd_terms m s n i 2
  rw [show 1+3*i=3*i+1 by omega] at h₁
  rw [show 2+3*i=3*i+2 by omega] at h₂
  have hz := m.hz
  rw [RowNewton.advance]
  simp only [zero_add]
  have hh : 0 ≤ m.z^i*((i:ℝ)+1) := by positivity
  linarith only [h₁,h₂,mul_nonneg hh (Fibre.shift_nn n s (3*i+4)),
    mul_nonneg hh (Fibre.shift_nn n s (3*i+5)),Fibre.row_nn m 3 s n (2*i+1) 3,
    mul_nonneg hz (Fibre.row_nn m 3 s n (2*i) 3)]

theorem boundary_terms (he : m.boundary=1) (n s i : ℕ) :
    m.z^i*((i:ℝ)+1)*(shifted n s (3*i+1)+2*shifted n s (3*i+2)+
      3*shifted n s (3*i+3)) ≤ value m n (2*i+2) s := by
  have hl := first_terms (Weighted.bare m) n s i
  have hr := odd_terms (Weighted.bare m) s n i 0
  simp only [zero_add,show (Weighted.bare m).z=m.z by rfl] at hl hr
  rw [unpack m _ _ (by omega),he,one_mul,show 2*i+2-1=2*i+1 by omega]
  unfold plain
  linarith only [hl,hr]

end Trio

end Patterns.Weighted.AxisFlow
