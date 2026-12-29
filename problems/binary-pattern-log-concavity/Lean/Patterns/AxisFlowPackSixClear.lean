import Patterns.AxisFlowPackSixCover

/-!
# Clearing the denominators of the two rate bounds

Both expressions share the same positive factors. Keep
the sign of the variance correction unrestricted here.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

namespace SixCheck

set_option maxHeartbeats 1500000 in
theorem clear {s A U G Z h N B d V Q P : ℝ}
    (hs : 0 < s) (hb : 0 < B) (ha : 0 < A) (hg : 0 < G) (hz : 0 < Z)
    (hh : 0 < h) (hu : 0 < U)
    (he : let diff := N-B*A
          let main := 32*N*B*d*d*(s+2)*Q*P*h*U
          let gain := 108*N*B*d*V*G*(14*s-3*U)*A*Z
          0 ≤ main+gain-225*(diff*diff)*s*G*h*U*Z) :
    25/24*(N/(B*A)-1)^2 ≤
      (d^2*(4*(s+2)*Q*P/(27*s*G*Z*A))+d*V*((14*s-3*U)/(2*s*h*U)))*(N/(B*A)) := by
  dsimp only at he
  field_simp
  linarith only [he]

def scale (b : Bool) : ℝ := if b then 14 else 20

def bottom (b : Bool) (t : ℝ) :=
  let D := scale b
  D*D*D*D*(t+3)*(t+4)

def top (b : Bool) (X t : ℝ) :=
  fiveNum X t (scale b) (if b then 1 else 3)

def up (b : Bool) (s q d t : ℝ) :=
  let T := t+4*d
  let N := q*(3*s+6)*T*(T+1)
  if b then N*(s+q-1+2*d) else N

def down (b : Bool) (s q d : ℝ) :=
  let B := (q+d)*(3*s+5)
  if b then B*(s+q-1+3*d) else B

def factor (b : Bool) (s q d t : ℝ) :=
  up b s q d t / (down b s q d * ((t+1)*(t+2)))

def base (b : Bool) (s q j d t : ℝ) :=
  4*(s+2)*(q+j+d+1)*top b (s+q) t /
    (27*s*((s+2-j)*(q+1)*(q+2))*bottom b t*((t+1)*(t+2)))

def correction (s j d t : ℝ) :=
  (14*s-3*(t+2*d+31))/(2*s*(2*j+d)*(t+2*d+31))

def keep (b : Bool) (d : ℝ) := if b then d else d-1

end SixCheck

end Patterns.Weighted.AxisFlow
