import Patterns.RecoveryGrowth

/-!
# Four strict bounds at the least possible value of T

Write N=4+x and T=2N-1. In each case the argument of gap is
the entire cleared difference, written in Horner form.
The proof checks the identities for an arbitrary natural x.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

def gain (N : ℕ) := (N+2)*(N-2)*(N-3)*(N+1)

def cost (N : ℕ) := 2*(N-1)^2

theorem initial2 (x : ℕ) :
    gain (4+x)*(2*(4+x)-1-3)*weight true 2 < 4*cost (4+x)*mass (2*(4+x)-1) 2 := by
  apply clear_mass
  rw [gain,cost,weight_more,show 4+x-1=3+x by omega,show 4+x-2=2+x by omega,
    show 4+x-3=1+x by omega,show 2*(4+x)-1=7+2*x by omega,
    show 7+2*x-3=4+2*x by omega,show Nat.factorial 2 = 2 by decide]
  norm_num [rising]
  apply gap (205248+x*(203744+x*(62384+x*(11688+x*(5664+x*(1544+x*(128))))))) (by positivity)
  ring

theorem initial3 (x : ℕ) :
    gain (4+x)*(2*(4+x)-1-3)*weight true 3 < 4*cost (4+x)*mass (2*(4+x)-1) 3 := by
  apply clear_mass
  rw [gain,cost,weight_more,show 4+x-1=3+x by omega,show 4+x-2=2+x by omega,
    show 4+x-3=1+x by omega,show 2*(4+x)-1=7+2*x by omega,
    show 7+2*x-3=4+2*x by omega,show Nat.factorial 3 = 6 by decide]
  norm_num [rising]
  apply gap (1244160+x*(870912+x*(196416+x*(292800+x*(232640+x*(64832+x*(7168+x*(256)))))))) (by positivity)
  ring

theorem initial4 (x : ℕ) :
    gain (4+x)*(2*(4+x)-1-3)*weight true 4 < 4*cost (4+x)*mass (2*(4+x)-1) 4 := by
  apply clear_mass
  rw [gain,cost,weight_more,show 4+x-1=3+x by omega,show 4+x-2=2+x by omega,
    show 4+x-3=1+x by omega,show 2*(4+x)-1=7+2*x by omega,
    show 7+2*x-3=4+2*x by omega,show Nat.factorial 4 = 24 by decide]
  norm_num [rising]
  apply gap (10575360+x*(9683712+x*(9407808+x*(11239296+x*(6586816+x*(1816064+x*(249984+x*(17152+x*(512))))))))) (by positivity)
  ring

theorem initial5 (x : ℕ) :
    gain (4+x)*(2*(4+x)-1-3)*weight true 5 < 4*cost (4+x)*mass (2*(4+x)-1) 5 := by
  apply clear_mass
  rw [gain,cost,weight_more,show 4+x-1=3+x by omega,show 4+x-2=2+x by omega,
    show 4+x-3=1+x by omega,show 2*(4+x)-1=7+2*x by omega,
    show 7+2*x-3=4+2*x by omega,show Nat.factorial 5 = 120 by decide]
  norm_num [rising]
  apply gap (124047360+x*(191557632+x*(270780672+x*(274416768+x*(148386432+x*(43071104+x*(7139968+x*(705792+x*(40448+x*(1024)))))))))) (by positivity)
  ring

end Patterns.Weighted.Recovery
