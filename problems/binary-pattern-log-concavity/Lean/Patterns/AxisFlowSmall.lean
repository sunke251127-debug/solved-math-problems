import Patterns.RecoveryLeft

/-!
# A second moment of the free length in two small rows

The existing flat bound pays for the limiting rate of the
reference. We also need room for its initial displacement.
At scores two and three the extra linear factor in the
remaining length is paid directly by the binomial.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Recovery

variable {b : ℕ}

theorem extra_two (hb : 2 ≤ b) :
    3*1*5*(b+3)^2*b*(b-1)*(b+3) < 48*Recovery.mass 5 b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 2+x-1=1+x by omega]
  suffices hh : 3*1*5*(2+x+3)^2*(2+x)*(1+x)*(2+x+3)*120 <
      48*(6*7*rising (2+x) 5) by
    rw [← clear_ways,ways_comm (2+x) 5,show Nat.factorial 5=120 by decide] at hh
    apply cancel_right (d:=120)
    simpa only [Recovery.mass,Nat.mul_assoc] using hh
  simp only [rising]
  apply Recovery.gap (4630320+x*(4607064+x*(1684800+x*(274320+x*(18000+216*x))))) (by positivity)
  ring

theorem extra_three (hb : 5 ≤ b) :
    4*3*6*(b+3)^2*b*(b-1)*(b+3) < 48*Recovery.mass 6 b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 5+x-1=4+x by omega]
  suffices hh : 4*3*6*(5+x+3)^2*(5+x)*(4+x)*(5+x+3)*720 <
      48*(7*8*rising (5+x) 6) by
    rw [← clear_ways,ways_comm (5+x) 6,show Nat.factorial 6=720 by decide] at hh
    apply cancel_right (d:=720)
    simpa only [Recovery.mass,Nat.mul_assoc] using hh
  simp only [rising]
  apply Recovery.gap (363294720+x*(220626432+x*(59315712+x*(10028160+
    x*(1178880+x*(85248+2688*x)))))) (by positivity)
  ring

end Patterns.Weighted.AxisFlow
