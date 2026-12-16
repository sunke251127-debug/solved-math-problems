import Patterns.AvoidSeries

/-! Starting columns and propagation along every admissible
diagonal. The boundary weight is allowed to be any nonnegative real. -/

noncomputable section
namespace Patterns.Weighted.Avoid
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

variable (m : Model) (p : ℕ)

private theorem scale_right (c : ℝ) (f g : Coeffs) :
    f ⊛ (c • g) = c • (f ⊛ g) := by
  rw [Length.comm,scale_product,Length.comm g]

theorem track_one (hp : 1 ≤ p) (hz : m.z=0) (s : ℕ) :
    edge p m.boundary ⊛ track m p 0 s = track m p 1 (s+1) := by
  rw [track_zero,track_succ,edge,add_left,scale_product,
    advance_step m p hp hz,unrestricted m p hp]

theorem initial (hz : m.z=0) :
    track m p 1 0 = edge p m.boundary := by
  rw [track_succ,← restricted m p hz,start]
  rfl

theorem track_step (hp : 1 ≤ p) (hz : m.z=0) (r s : ℕ) :
    step p ⊛ track m p (r+1) s = track m p (r+2) (s+1) := by
  rw [track_succ,track_succ,add_right,scale_right,
    advance_step m p hp hz,advance_step m p hp hz]

theorem zero_factors (hp : 1 ≤ p) (s : ℕ) :
    Factors (edge p m.boundary) (track m p 0 s) (s+1) := by
  rw [track_zero]
  have hu := Factors.single (edge_kernel p m.hb) unit_kernel (unit_edge p _)
  induction s with
  | zero => rw [start]; exact hu
  | succ s ih =>
    rw [← unrestricted m p hp,Length.comm]
    exact ih.product hu

theorem factors (hp : 1 ≤ p) (hz : m.z=0) (r s : ℕ) (hr : r ≤ s) :
    Factors (step p) (track m p (r+1) s) (s+1) := by
  induction s generalizing r with
  | zero =>
    rw [show r=0 by omega,initial m p hz]
    exact Factors.single (step_kernel p) (edge_kernel p m.hb) (edge_step p m.hb)
  | succ s ih =>
    cases r with
    | zero =>
      have hu : unitPart ⊛ track m p 1 s = track m p 1 (s+1) := by
        rw [track_succ,track_succ,add_right,scale_right,unrestricted m p hp,
          unrestricted m p hp]
      rw [← hu,Length.comm]
      exact (ih 0 (by omega)).product
        (Factors.single (step_kernel p) unit_kernel (unit_step_order p))
    | succ r =>
      rw [← track_step m p hp hz,Length.comm]
      exact (ih r (by omega)).product (Factors.self (step_kernel p))

end Patterns.Weighted.Avoid
