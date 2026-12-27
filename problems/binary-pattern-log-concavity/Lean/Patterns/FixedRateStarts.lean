import Patterns.RecoveryPositive

/-!
# Three polynomial comparisons at the least height

The two score factors together introduce N+3. For b=3
start at N=5 and test N=4 separately. The two other
polynomials have positive coefficients already at N=4.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

theorem start3 (x : ℕ) :
    gain (5+x)*(5+x+3)*(2*(5+x)-1-3)*Recovery.weight false 3 <
      4*Recovery.cost (5+x)*Recovery.mass (2*(5+x)-1) 3 := by
  apply clear_mass
  rw [gain,Recovery.cost,weight_flat,show 5+x-1=4+x by omega,
    show 5+x-2=3+x by omega,show 5+x-3=2+x by omega,
    show 2*(5+x)-1=9+2*x by omega,show 9+2*x-3=6+2*x by omega,
    show Nat.factorial 3=6 by decide]
  norm_num [rising]
  apply Recovery.gap (2909184+x*(1482112+x*(339200+x*(398816+x*(240416+x*(58784+x*(6368+x*(256)))))))) (by positivity)
  ring

theorem start4 (x : ℕ) :
    gain (4+x)*(4+x+3)*(2*(4+x)-1-3)*Recovery.weight false 4 <
      4*Recovery.cost (4+x)*Recovery.mass (2*(4+x)-1) 4 := by
  apply clear_mass
  rw [gain,Recovery.cost,weight_flat,show 4+x-1=3+x by omega,
    show 4+x-2=2+x by omega,show 4+x-3=1+x by omega,
    show 2*(4+x)-1=7+2*x by omega,show 7+2*x-3=4+2*x by omega,
    show Nat.factorial 4=24 by decide]
  norm_num [rising]
  apply Recovery.gap (17349120+x*(22328064+x*(15052608+x*(9658752+x*(4865152+x*(1420928+x*(221760+x*(17152+x*(512))))))))) (by positivity)
  ring

theorem start5 (x : ℕ) :
    gain (4+x)*(4+x+3)*(2*(4+x)-1-3)*Recovery.weight false 5 <
      4*Recovery.cost (4+x)*Recovery.mass (2*(4+x)-1) 5 := by
  apply clear_mass
  rw [gain,Recovery.cost,weight_flat,show 4+x-1=3+x by omega,
    show 4+x-2=2+x by omega,show 4+x-3=1+x by omega,
    show 2*(4+x)-1=7+2*x by omega,show 7+2*x-3=4+2*x by omega,
    show Nat.factorial 5=120 by decide]
  norm_num [rising]
  apply Recovery.gap (234639360+x*(416428032+x*(406563072+x*(285783168+x*(134562432+x*(39077504+x*(6832768+x*(705792+x*(40448+x*(1024)))))))))) (by positivity)
  ring

end Patterns.Weighted.FixedRate
