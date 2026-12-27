import Period

/-! One 44-cell step in any position. It adds one to the minimum
exponent and doubles the ordinary step when evaluated at one. -/
namespace Hex.Honey.Charge
open Mode
variable {R : Type} [CommSemiring R]

def wideBlock (z : R) : Mode → Mode → R
  | blocked,blocked => z^5*(52+172*z+240*z^2+160*z^3+44*z^4+4*z^5)
  | blocked,free => z^5*(16+48*z+48*z^2+16*z^3)
  | blocked,high => z^4*(16+48*z+48*z^2+16*z^3)
  | free,blocked => z^5*(30+134*z+244*z^2+196*z^3+62*z^4+6*z^5)
  | free,free => z^5*(8+40*z+56*z^2+24*z^3)
  | free,high => z^4*(8+40*z+56*z^2+24*z^3)
  | high,blocked => z^6*(44+76*z+36*z^2+4*z^3)
  | high,free => z^6*(16+16*z)
  | high,high => z^5*(16+16*z)

def wideStride (v : Vec R) (z : R) : Vec R :=
  ⟨v.a*(52+172*z+240*z^2+160*z^3+44*z^4+4*z^5) +
   v.b*(74+210*z+280*z^2+200*z^3+62*z^4+6*z^5),
   2*(stride v z).b⟩

set_option maxHeartbeats 3000000 in
theorem wide_modes (d : ℕ) (v : Vec R) (o : Mode) (z : R) :
    openAt d v z blocked * wideBlock z blocked o +
    openAt d v z free * wideBlock z free o +
    openAt d v z high * wideBlock z high o = openAt (d+5) (wideStride v z) z o := by
  cases o <;> simp only [openAt,wideBlock,wideStride,stride,pow_add] <;> ring

def travel (z : R) (v : Vec R) : ℕ → Vec R
  | 0 => v
  | n+1 => stride (travel z v n) z

def finish (v : Vec R) (z : R) := v.a+(1+z)*v.b

def moved (l r : ℕ) (z : R) := finish (travel z (wideStride (after 0 z l) z) r) z

theorem moved_one (l r : ℕ) : moved l r (1:ℕ)=2*Q 0 (l+1+r) (1:ℕ) := by
  have g (r : ℕ) : travel 1 (wideStride (after 0 (1:ℕ) l) 1) r=
      ⟨2*(after 0 1 (l+1+r)).a,2*(after 0 1 (l+1+r)).b⟩ := by
    induction r with
    | zero =>
      simp only [travel,after,wideStride,stride]
      congr 1
      ring
    | succ r ih =>
      rw [travel,ih,← add_assoc,after]
      simp only [stride]
      congr 1 <;> ring
  rw [moved,g,finish,Q]
  dsimp only
  ring

end Hex.Honey.Charge
