import BillForm
import BillTables
import WidePeriod

/-! The three flags compress to two coordinates. This is an
identity of recurrences, independent of the length of the path. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])

variable {R : Type} [CommSemiring R]

def emit (d : ℕ) (v : Vec R) (z : R) : Strip R :=
  ⟨z^(d+1)*v.a,z^(d+1)*v.b,z^d*v.b⟩

theorem close_emit (d : ℕ) (v : Vec R) (z : R) :
    shut z (emit d v z)=z^(d+1)*finish v z :=
  reduce_end d v z

theorem six_left (z : R) : tally z sixAtEnd=emit 2 (seed 0 z) z := by
  norm_num [tally,sixAtEnd,assess,seed,emit]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem eight_left (z : R) : tally z eightAtEnd=emit 3 (seed 1 z) z := by
  norm_num [tally,eightAtEnd,assess,seed,emit]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem six_right (z : R) : tally z sixAtEnd=fullEnd z (tally z sixP) := by
  simp [tally,sixAtEnd,sixP,assess,fullEnd,shut]
  ring

theorem eight_right (z : R) : tally z eightAtEnd=fullEnd z (tally z eightP) := by
  simp [tally,eightAtEnd,eightP,assess,fullEnd,shut]
  ring

def relay (h : Strip Poly) (z : R) (v : Strip R) :=
  passBill z (passBill z v (tally z fourP)) (tally z h)

set_option maxHeartbeats 3000000 in
theorem regular_step (d : ℕ) (v : Vec R) (z : R) :
    relay sixP z (emit d v z)=emit (d+4) (stride v z) z := by
  simp [relay,emit,stride,passBill,tally,fourP,sixP,assess,billWeight,linkPay,
    off,lit,can,pow_add]
  refine ⟨?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 3000000 in
theorem wide_step (d : ℕ) (v : Vec R) (z : R) :
    relay eightP z (emit d v z)=emit (d+5) (wideStride v z) z := by
  simp [relay,emit,wideStride,stride,passBill,tally,fourP,eightP,assess,billWeight,linkPay,
    off,lit,can,pow_add]
  refine ⟨?_,?_,?_⟩ <;> ring

end Hex.Honey.Charge
