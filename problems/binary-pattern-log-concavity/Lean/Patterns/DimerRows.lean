import Patterns.DimerInduction

/-! Rows by number of slots. The initial boundary may have any
nonnegative weight. Extra free legs are allowed without a bound. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

section
variable {Z : ℝ}

def tiles (m : Model Z) (p c : ℕ) : ℕ → Coeffs
  | 0 => parts unitPart c
  | 1 => edge p m.boundary ⊛ parts unitPart c
  | i+2 => step p ⊛ tiles m p c (i+1)+m.z • (domino p ⊛ tiles m p c i)

variable (m : Model Z) (p c : ℕ)

theorem free_nn (n : ℕ) : 0 ≤ parts unitPart c n := by
  cases c with
  | zero => simp [parts]; split <;> norm_num
  | succ c => exact (unit_kernel.factors _ (by omega : 1 ≤ c+1)).reg.nn n

theorem tiles_nn (j n : ℕ) : 0 ≤ tiles m p c j n := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    match j with
    | 0 => exact free_nn _ _
    | 1 => exact convolve_nn (edge_kernel _ m.hb).nn (free_nn _) _
    | i+2 =>
      rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact add_nonneg (convolve_nn (step_kernel p).nn (ih (i+1) (by omega)) n)
        (mul_nonneg m.hz (convolve_nn (domino_nn p) (ih i (by omega)) n))

theorem with_step (j n : ℕ) :
    (step p ⊛ tiles m p c j) n ≤ tiles m p c (j+1) n := by
  cases j with
  | zero =>
    rw [tiles,tiles,Avoid.edge,Length.add_left,Pi.add_apply,scale_product,Pi.smul_apply,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (convolve_nn unit_kernel.nn (free_nn c) n))
  | succ j =>
    conv_rhs => rw [tiles]
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg m.hz (convolve_nn (domino_nn p) (tiles_nn m p c j) n))

end

-- Only the old marked estimate uses the unit activity cap.
variable (m : Model) (p c : ℕ)

theorem tiles_marked (hp : 3 ≤ p) (j : ℕ) : Marked p (c+j) (tiles m p c j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact marked_free p c
    | 1 =>
      rw [tiles,Length.comm]
      exact (marked_free p c).product (marked_edge p m.hb) (free_nn c) (edge_kernel _ m.hb).nn
    | i+2 =>
      rw [tiles]
      exact Marked.next hp (ih i (by omega)) (ih (i+1) (by omega))
        (tiles_nn m p c i) (with_step m p c i) m.hz m.hz'

theorem tiles_moment (hp : 3 ≤ p) (j n : ℕ) :
    6*(step p ⊛ moment (tiles m p c j)) n ≤ ((c+j:ℕ):ℝ)*
      (6*(moment (step p) ⊛ tiles m p c j) n+(step p ⊛ tiles m p c j) n) :=
  tiles_marked m p c hp j n

end Patterns.Weighted.Dimer
