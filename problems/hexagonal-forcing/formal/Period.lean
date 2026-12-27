import OpenSums

/-! A polynomial recurrence over any commutative semiring.
The second coordinate is shared by the two free outlet values,
at consecutive exponents. -/
namespace Hex.Honey.Charge
open Mode

structure Vec (R : Type) where
  a : R
  b : R

variable {R : Type} [CommSemiring R]

def seed (r : ℕ) (z : R) : Vec R :=
  let u : ℕ := 2^(r+1)
  ⟨2*(1+z)^2*(z+↑(3*u-1)),2*(1+z)*↑u⟩

def stride (v : Vec R) (z : R) : Vec R :=
  ⟨v.a*(4*(1+z)*(z^4+6*z^3+15*z^2+14*z+6)) +
       v.b*(2*(1+z)*(3*z^4+16*z^3+36*z^2+32*z+17)),
   v.a*(8*(1+z)^3) + v.b*(4*(1+z)*(3*z^2+4*z+3))⟩

def after (r : ℕ) (z : R) : ℕ → Vec R
  | 0 => seed r z
  | n+1 => stride (after r z n) z

def Q (r n : ℕ) (z : R) :=
  (after r z n).a + (1+z)*(after r z n).b

def openAt (d : ℕ) (v : Vec R) (z : R) : Mode → R
  | blocked => z^(d+1)*v.a
  | free => z^(d+1)*v.b
  | high => z^d*v.b

def block (z : R) : Mode → Mode → R
  | blocked,blocked => z^4*(24+80*z+116*z^2+84*z^3+28*z^4+4*z^5)
  | blocked,free => z^4*(8+24*z+24*z^2+8*z^3)
  | blocked,high => z^3*(8+24*z+24*z^2+8*z^3)
  | free,blocked => z^4*(14+62*z+116*z^2+100*z^3+38*z^4+6*z^5)
  | free,free => z^4*(4+20*z+28*z^2+12*z^3)
  | free,high => z^3*(4+20*z+28*z^2+12*z^3)
  | high,blocked => z^5*(20+36*z+20*z^2+4*z^3)
  | high,free => z^5*(8+8*z)
  | high,high => z^4*(8+8*z)

set_option maxHeartbeats 2500000 in
theorem reduce_modes (d : ℕ) (v : Vec R) (o : Mode) (z : R) :
    openAt d v z blocked * block z blocked o +
    openAt d v z free * block z free o +
    openAt d v z high * block z high o = openAt (d+4) (stride v z) z o := by
  cases o <;> simp only [openAt,block,stride,pow_add] <;> ring

theorem reduce_end (d : ℕ) (v : Vec R) (z : R) :
    openAt d v z blocked + z*(openAt d v z free + openAt d v z high) =
      z^(d+1)*(v.a + (1+z)*v.b) := by
  simp only [openAt,pow_succ]
  ring

def traceK (z : R) := 4*(z+1)*(z^4+6*z^3+18*z^2+18*z+9)
def detK (z : R) := 16*(z+1)^2*(z^2+1)^2

set_option maxHeartbeats 6000000 in
theorem recurrence (r n : ℕ) (z : R) :
    Q r (n+2) z + detK z * Q r n z = traceK z * Q r (n+1) z := by
  simp only [Q,after,stride,traceK,detK]
  ring

end Hex.Honey.Charge
