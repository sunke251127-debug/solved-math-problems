import WordStride
import StripAlgebra
import PathWords

/-! The end and internal tables for a path of any admissible sizes. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {R : Type} [CommSemiring R] {L W : List ℕ} {n k d r j : ℕ}

theorem edge_left (b : d≤3) (z : R) : tally z (edge d)=emit (2+d) (seed d z) z := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  · exact six_left z
  · exact eight_left z
  · norm_num [tally,edge,tenAtEnd,assess,seed,emit]
    refine ⟨?_,?_,?_⟩ <;> ring
  norm_num [tally,edge,dozenAtEnd,assess,seed,emit]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem edge_right (b : d≤3) (z : R) : tally z (edge d)=fullEnd z (tally z (plane d)) := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  · exact six_right z
  · exact eight_right z
  · simp [tally,edge,plane,tenAtEnd,tenP,assess,fullEnd,shut]
    ring
  simp [tally,edge,plane,dozenAtEnd,dozenP,assess,fullEnd,shut]
  ring

set_option maxHeartbeats 4200000 in
theorem ten_step (h : ℕ) (v : Vec R) (z : R) :
    relay tenP z (emit h v z)=emit (h+6) (grow 2 v z) z := by
  norm_num [relay,emit,grow,gain,stride,passBill,tally,fourP,tenP,assess,billWeight,linkPay,
    off,lit,can,pow_add]
  refine ⟨?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 4200000 in
theorem dozen_step (h : ℕ) (v : Vec R) (z : R) :
    relay dozenP z (emit h v z)=emit (h+7) (grow 3 v z) z := by
  norm_num [relay,emit,grow,gain,stride,passBill,tally,fourP,dozenP,assess,billWeight,linkPay,
    off,lit,can,pow_add]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem plane_step (b : d≤3) (h : ℕ) (v : Vec R) (z : R) :
    relay (plane d) z (emit h v z)=emit (h+4+d) (grow d v z) z := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  · rw [grow_zero];exact regular_step h v z
  · rw [grow_one];exact wide_step h v z
  · exact ten_step h v z
  exact dozen_step h v z

end Hex.Honey.Charge
