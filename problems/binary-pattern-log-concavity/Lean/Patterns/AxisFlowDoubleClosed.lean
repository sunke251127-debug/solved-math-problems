import Patterns.AxisFlowDoubleRoot

/-!
# An exact correction at zero excess

The second root is 1 − t. Retaining its sign
gives the identity for both parities.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem double_root_power (hu : u^2=u+z) (r : ℕ) :
    u^(r+2+1) = u^(r+1+1)+z*u^(r+1) := by
  rw [show r+2+1=r+1+2 by omega,pow_add,hu,pow_succ u (r+1)]
  ring

theorem DoubleRoot.closed (h : DoubleRoot z t e) (r : ℕ) :
    pol z r = doubleScale t e r-e*(1-t)^(r+1) := by
  unfold doubleScale
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      rw [pol,pow_one,pow_one]
      linarith only [h.pair]
    | 1 =>
      rw [pol,show 1+1=(2:ℕ) by rfl]
      linarith only [h.pair]
    | r+2 =>
      have he : (1-t)^2=1-t+z := by linarith only [h.square]
      rw [pol,ih (r+1) (by omega),ih r (by omega),
        double_root_power h.square r,double_root_power he r]
      ring

theorem DoubleRoot.identities (h : DoubleRoot z t e) (r : ℕ) :
    doubleScale t e (r+2) = doubleScale t e (r+1) + z*doubleScale t e r ∧
    (doubleScale t e (r+1) + 2*(z*doubleScale t e r))*e = doubleScale t e (r+1) := by
  rw [h.ratio (r+1),h.ratio r]
  constructor
  · linear_combination doubleScale t e r*h.square
  linear_combination t*doubleScale t e r*h.pair - 2*e*doubleScale t e r*h.square

end Patterns.Weighted.AxisFlow
