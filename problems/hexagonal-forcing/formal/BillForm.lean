import BillPackets

/-! A meter charges exactly one shared flag. These identities
work with arbitrary multiplicities in each of the three packets. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])

variable {R : Type} [CommSemiring R]

def passBill (z : R) (v h : Strip R) : Strip R :=
  ⟨h.c*billWeight z v off+h.s*billWeight z v can+h.t*billWeight z v lit,
    h.s*billWeight z v off,h.t*billWeight z v off⟩

def balance (z : R) (v h : Strip R) :=
  h.c*billWeight z v off+h.s*billWeight z v can+h.t*billWeight z v lit

def shut (z : R) (v : Strip R) := v.c+z*(v.s+v.t)
def fullEnd (z : R) (h : Strip R) : Strip R := ⟨shut z h,h.s,h.t⟩

theorem shut_bill (z : R) (v h : Strip R) :
    balance z v (fullEnd z h)=shut z (passBill z v h) := by
  simp only [balance,passBill,fullEnd,shut]
  ring

theorem fold_initial (h : Strip Poly) (j : ℕ) :
    foldBill (blockEnd h) (checkAt j)=meter (tally X₀ h) j := by
  funext t n
  change ((blockEnd h).map (combined (checkAt j) t n)).sum=_
  erw [blockEnd,bill_sum,List.map_append,List.sum_append,List.map_append,List.sum_append,
    sum_initial off,sum_initial can,sum_initial lit,← coeff_add,← coeff_add,meter]
  congr 1
  simp only [billWeight,tally]
  ring

theorem fold_final (h : Strip Poly) (v : Strip ℕ[X]) (j : ℕ) :
    ((blockEnd h).map fun a => meter v j a.1 a.2.2).sum=(balance X₀ v (tally X₀ h)).coeff j := by
  erw [blockEnd,bill_sum,List.map_append,List.sum_append,List.map_append,List.sum_append,
    sum_final off,sum_final can,sum_final lit,← coeff_add,← coeff_add]
  rfl

set_option maxHeartbeats 600000 in
theorem fold_inside (h : Strip Poly) (v : Strip ℕ[X]) (j : ℕ) :
    foldBill (blockInside h) (meter v j)=meter (passBill X₀ v (tally X₀ h)) j := by
  funext t n
  change ((blockInside h).map (combined (meter v j) t n)).sum=_
  rw [blockInside,bill_sum]
  simp only [List.map_append,List.sum_append]
  erw [sum_inside off off,sum_inside off can,sum_inside off lit,sum_inside can off,
    sum_inside lit off,← coeff_add,← coeff_add,← coeff_add,← coeff_add,meter]
  congr 1
  simp only [passBill,billWeight,tally]
  ring

end Hex.Honey.Charge
