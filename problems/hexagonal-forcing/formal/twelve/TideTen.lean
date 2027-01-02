import TideCycle

/-! Check the exact congruence condition for the least positive increment. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores.Grading
open Grow.Rooms World
variable {D E : World} {r d l v j n b : ℕ}
set_option maxRecDepth 32000
set_option maxHeartbeats 26000000
def special (a b : ℤ) : Prop :=
  a%2=1 ∧ a%5≠0 ∧ b%10=a%10

instance (a b : ℤ) : Decidable (special a b) := by unfold special; infer_instance

theorem special_box :
    ∀ i ∈ List.range 20, ∀ j ∈ List.range 20,
      Test (residue 10 i j) ↔ special i j := by decide +kernel

end Shores.Grading

end Hex.Honey
