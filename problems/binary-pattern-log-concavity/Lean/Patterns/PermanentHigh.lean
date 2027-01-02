import Patterns.RecoveryFlatOdd

/-!
# Three finite score cutoffs for the exceptional pairs

For b=2,3,4 the largest possible parameter factors are 175,
252 and 441. Translate k to the first excluded score. All
coefficients of each cleared difference are strictly positive.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Recovery

variable {k : ℕ}

theorem after5 (hk : 15 ≤ k) :
    (k+1)*line k*175*2*(2-1) < 4*Recovery.mass (2*k) 2 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hk
  apply clear_mass
  rw [line,show 15+x-2=13+x by omega,
    show 2*(15+x)-3=27+2*x by omega,show Nat.factorial 2=2 by decide]
  norm_num [rising]
  apply Recovery.gap (5056+x*(160636+x*(35748+x*(2632+x*(64))))) (by positivity)
  ring

theorem after6 (hk : 8 ≤ k) :
    (k+1)*line k*252*3*(3-1) < 4*Recovery.mass (2*k) 3 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hk
  apply clear_mass
  rw [line,show 8+x-2=6+x by omega,
    show 2*(8+x)-3=13+2*x by omega,show Nat.factorial 3=6 by decide]
  norm_num [rising]
  apply Recovery.gap (747792+x*(1256112+x*(511072+x*(83200+x*(5696+x*(128)))))) (by positivity)
  ring

theorem after7 (hk : 7 ≤ k) :
    (k+1)*line k*441*4*(4-1) < 4*Recovery.mass (2*k) 4 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hk
  apply clear_mass
  rw [line,show 7+x-2=5+x by omega,
    show 2*(7+x)-3=11+2*x by omega,show Nat.factorial 4=24 by decide]
  norm_num [rising]
  apply Recovery.gap (14618880+x*(24231456+x*(11610240+x*(2443168+x*(250688+x*(12416+x*(256))))))) (by positivity)
  ring

end Patterns.Weighted.Permanent
