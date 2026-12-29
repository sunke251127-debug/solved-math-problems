import Patterns.AxisFlowPackFiveCover
import Patterns.AxisFlowPivotScaledTest

/-!
# Recovering a ratio comparison from the polynomial sign

This calculation only needs signs for the denominators. In
particular it makes no sign assumption on the lower bound for
the variance correction. The parameters are kept separate so
that clearing denominators does not expand the whole polynomial.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace FiveCheck
open Packed

set_option maxHeartbeats 1000000 in
theorem clear_test {D S N B A Z H R M F Q P : ℝ}
    (hs : 0 < S) (hb : 0 < B) (ha : 0 < A) (hz : 0 < Z)
    (hh : 0 < H) (hr : 0 < R) (hm : 0 < M)
    (h : let diff := N-B*A
         let lhs := 250*F*(diff*diff)*S*Z
         let rhs := M*D*D*N*B
         let core := rhs*(S+2)*Q*P-lhs
         0 ≤ core*H*R+rhs*250*Z*A*(14*S-2*R)) :
    F/M*(N/(B*A)-1)^2 ≤ D^2*
      ((S+2)*Q*P/(250*S*Z*A)+(14*S-2*R)/(S*H*R))*(N/(B*A)) := by
  dsimp only at h
  field_simp
  linarith only [h]

def cubic (X t : ℝ) :=
  2500*((t+1)*(t+2))*(t+3)+500*(5*X-t)*(t+2)*(t+3)+50*(5*X-t)*(5*X-6-t)*(t+3)+
    (5*X-t)*(5*X-6-t)*(10*X-26-3*t)

theorem cubic_eq (X t : ℝ) : cubic X t = 250 * FiveMoment.poly X t := by
  unfold cubic FiveMoment.poly FiveMoment.innerPoly FiveMoment.tailPoly
    FiveMoment.firstWeight FiveMoment.secondWeight FiveMoment.thirdWeight
  ring

end FiveCheck
end Patterns.Weighted.AxisFlow
