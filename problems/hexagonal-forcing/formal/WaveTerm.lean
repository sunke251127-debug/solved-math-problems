import Period

/-! An auxiliary solution of the same scalar recurrence, written
without subtraction so that positivity is immediate. -/
namespace Hex.Honey.Charge
variable {R : Type} [CommSemiring R]

def pulse (z : R) : ℕ → Vec R
  | 0 => ⟨1,4*(1+z)*(3*z^2+4*z+3)⟩
  | n+1 =>
    let v := pulse z n
    ⟨v.a*(4*(1+z)*(z^4+6*z^3+15*z^2+14*z+6))+v.b,
     v.a*(8*(1+z)^3)*(2*(1+z)*(3*z^4+16*z^3+36*z^2+32*z+17))+
       v.b*(4*(1+z)*(3*z^2+4*z+3))⟩

def wave (z : R) (l : ℕ) := (pulse z l).a

theorem wave_zero (z : R) : wave z 0=1 := rfl

theorem wave_one (z : R) : wave z 1=traceK z := by
  simp only [wave,pulse,traceK]
  ring

set_option maxHeartbeats 1500000 in
theorem wave_next (z : R) (l : ℕ) :
    wave z (l+2)+detK z*wave z l=traceK z*wave z (l+1) := by
  simp only [wave,pulse,traceK,detK]
  ring

end Hex.Honey.Charge
