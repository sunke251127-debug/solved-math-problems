import WordStride

/-! Separate the 13-cell connector from each 22, 31, 40 or 49-cell
patch. The two cut edges point in opposite directions in the order,
so the equality holds for their product, in this order. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {R : Type} [CommSemiring R] {L W : List ℕ} {n k d r j : ℕ}

def connector (z : R) : Mode → Mode → R
  | blocked,blocked => z+3*z^2+2*z^3
  | blocked,free => z+z^2
  | blocked,high => 2*z
  | free,blocked => 3*z^2+3*z^3
  | free,free => z+z^2
  | free,high => 2*z
  | high,blocked => 2*z^2
  | _,_ => 0

def panel (d : ℕ) (z : R) : Mode → Mode → R
  | blocked,blocked =>
    let u : R := ↑(2^d-1 : ℕ)
    z^(d+3)*(10+12*u+(18+20*u)*z+(10+8*u)*z^2+2*z^3)
  | free,blocked =>
    let u : R := ↑(2^d-1 : ℕ)
    z^(d+3)*(6+8*u+(18+20*u)*z+(14+12*u)*z^2+2*z^3)
  | high,blocked => z^(d+3)*(4*2^d*(1+z))
  | high,_ => 0
  | _,free => z^(d+3)*(4*2^d*(1+z))
  | _,high => z^(d+2)*(4*2^d*(1+z))

def contract (v : Mode → R) (f : Mode → Mode → R) (o : Mode) :=
  v blocked*f blocked o+v free*f free o+v high*f high o

theorem cast_minus (d : ℕ) : (2:R)^d=1+↑(2^d-1 : ℕ) := by
  have h := congrArg (fun t : ℕ => (t : R))
    (show 2^d=1+(2^d-1) by have := Nat.two_pow_pos d;omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using h

set_option maxHeartbeats 4200000 in
theorem contract_pair (h d : ℕ) (v : Vec R) (z : R) (o : Mode) :
    contract (contract (openAt h v z) (connector z)) (panel d z) o =
      openAt (h+4+d) (grow d v z) z o := by
  cases o <;> simp only [contract,openAt,connector,panel,grow,gain,stride,pow_add,
    cast_minus (R:=R) d] <;> ring

end Hex.Honey.Charge
