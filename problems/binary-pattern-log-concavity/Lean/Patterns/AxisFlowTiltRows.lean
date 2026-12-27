import Patterns.AxisFlowTiltRise
import Patterns.AxisFlowZone

/-!
# The same tilt for the four finite rows

Use the recursive cost distribution as a positive
linear map. Both the initial delay and the boundary
weight enter before applying the length kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

variable {Z : ℝ}

def pointMass (a : ℕ) : OffsetSum where
  toFun f := f a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def costSum (m : Model Z) (p : ℕ) : ℕ → ℕ → OffsetSum
  | 0, a => pointMass a
  | 1, a => (∑ j ∈ range p, pointMass (a+j+1)) + m.boundary • pointMass a
  | i+2, a => (∑ j ∈ range p, costSum m p (i+1) (a+j+1)) + m.z • costSum m p i (a+p)

theorem cost_one (m : Model Z) (p a : ℕ) (f : ℕ → ℝ) :
    costSum m p 1 a f = (∑ j ∈ range p, f (a+j+1)) + m.boundary*f a := by
  simp only [costSum,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] <;> rfl

theorem cost_pair (m : Model Z) (p i a : ℕ) (f : ℕ → ℝ) :
    costSum m p (i+2) a f =
      (∑ j ∈ range p, costSum m p (i+1) (a+j+1) f) + m.z*costSum m p i (a+p) f := by
  rw [costSum,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem cost_mono (m : Model Z) (p i a : ℕ) : Monotone (costSum m p i a) := by
  induction i using Nat.twoStepInduction generalizing a with
  | zero => exact fun _ _ h => h a
  | one =>
    intro f g h
    rw [cost_one,cost_one]
    exact add_le_add (sum_le_sum fun _ _ => h _) (mul_le_mul_of_nonneg_left (h _) m.hb)
  | more i ih ih' =>
    intro f g h
    rw [cost_pair,cost_pair]
    exact add_le_add (sum_le_sum fun _ _ => ih' _ h) (mul_le_mul_of_nonneg_left (ih _ h) m.hz)

theorem cost_row (m : Model Z) (p n i a : ℕ) :
    weightedRow (costSum m p i a) n = tier m p n i a := by
  funext s
  change costSum m p i a (shifted n s) = row m p s n i a
  induction i using Nat.twoStepInduction generalizing a with
  | zero => rfl
  | one => exact cost_one _ _ _ _
  | more i ih ih' =>
    rw [cost_pair,row]
    simp only [ih,ih']

def Tests (m : Model Z) (p n i a s : ℕ) : Prop :=
  ∃ q M v : ℝ, Concentrated (costSum m p i a) n s q M v

theorem Tests.rise {m : Model Z} (h : Tests m p n i a s) :
    3/8 ≤ freeMean (tier m p (n+1) i a) (s+1)-freeMean (tier m p n i a) (s+1) ∧
    freeMean (tier m p (n+1) i a) (s+1)-freeMean (tier m p n i a) (s+1) ≤ 1 := by
  obtain ⟨_,_,_,hh⟩ := h
  simpa only [cost_row] using hh.rise

end Patterns.Weighted.AxisFlow
