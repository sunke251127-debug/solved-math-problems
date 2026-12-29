import Patterns.AxisFlowPackSound

/-!
# The four powers of the rescaled activity

The determinant after clearing a square root is cubic.
The two coefficients of the cleared mean polynomial
are a and f. The other linear polynomial has entries
r and s. The definition is shared by real and packed
arithmetic.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

structure Cubic (T : Type) where
  zero : T
  one : T
  two : T
  three : T

def cubic {T : Type} [Add T] [Sub T] [Mul T] (c w k a f r s : T) : Cubic T :=
  ⟨r*(c*w*a-r), k*(a*a)+c*w*(r*f+s*a)-c*r*s,
    c*k*a*f+s*(c*w*f-s), k*(f*f)⟩

def valueAt (p : Cubic ℝ) (t : ℝ) :=
  p.zero+p.one*t+p.two*t^2+p.three*t^3

theorem cubic_formula (w k a f r s t : ℝ) :
    valueAt (cubic 2 w k a f r s) t =
      t*k*(a+t*f)^2+(r+t*s)*(2*w*(a+t*f)-(r+t*s)) := by
  dsimp [valueAt,cubic]
  ring

structure Agrees (x : ℝ) (p : Cubic Pair) (q : Cubic ℝ) : Prop where
  zero : Models x p.zero q.zero
  one : Models x p.one q.one
  two : Models x p.two q.two
  three : Models x p.three q.three

theorem agrees_cubic {W K A F R S : Pair} {w k a f r s x : ℝ}
    (hw : Models x W w) (hk : Models x K k) (ha : Models x A a) (hf : Models x F f)
    (hr : Models x R r) (hs : Models x S s) :
    Agrees x (cubic (num 2) W K A F R S) (cubic 2 w k a f r s) := by
  have h : Models x (num 2) 2 := by simpa using models_num x 2
  have hh := h.mul hw
  exact ⟨hr.mul ((hh.mul ha).sub hr),
    ((hk.mul (ha.mul ha)).add (hh.mul ((hr.mul hf).add (hs.mul ha)))).sub ((h.mul hr).mul hs),
    (((h.mul hk).mul ha).mul hf).add (hs.mul ((hh.mul hf).sub hs)),
    hk.mul (hf.mul hf)⟩

end Packed
end Patterns.Weighted.AxisFlow
