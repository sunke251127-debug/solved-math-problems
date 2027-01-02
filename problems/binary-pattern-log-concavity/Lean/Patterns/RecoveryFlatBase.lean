import Patterns.RecoveryGrowth

/-!
# Four base cases with no dimer in the middle count

The ceiling bounds the parameter factor (j+2)P² after accounting
for the two possible lengths. The affine cases b=4 and b≥5
retain the dependence on the score.
-/

noncomputable section
namespace Patterns.Weighted.Recovery

def line (k : ℕ) := (k-2)*(2*k-3)

def ceiling (k b : ℕ) :=
  if b=2 then 125 else if b=3 then 180 else if b=4 then 49*(k+2) else (k+3)*(b+3)^2

def flat (k b : ℕ) := (k+1)*line k*ceiling k b*b*(b-1) < 4*mass (2*k) b

theorem base2 {k : ℕ} (hk : 3 ≤ k) : flat k 2 := by
  rcases (by omega : k=3 ∨ k=4 ∨ k=5 ∨ 6 ≤ k) with rfl|rfl|rfl|h
  · unfold flat; decide
  · unfold flat; decide
  · unfold flat; decide
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold flat
  apply clear_mass
  rw [line,show 6+x-2=4+x by omega,
    show 2*(6+x)-3=9+2*x by omega,show Nat.factorial 2=2 by decide]
  norm_num [ceiling,rising]
  apply gap (6496+x*(1124+x*(1988+x*(728+x*(64))))) (by positivity)
  ring

theorem base3 {k : ℕ} (hk : 3 ≤ k) : flat k 3 := by
  rcases (by omega : k=3 ∨ 4 ≤ k) with rfl|h
  · unfold flat; decide
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold flat
  apply clear_mass
  rw [line,show 4+x-2=2+x by omega,
    show 2*(4+x)-3=5+2*x by omega,show Nat.factorial 3=6 by decide]
  norm_num [ceiling,rising]
  apply gap (32400+x*(9360+x*(26816+x*(17728+x*(3136+x*(128)))))) (by positivity)
  ring

theorem base4 {k : ℕ} (hk : 3 ≤ k) : flat k 4 := by
  rcases (by omega : k=3 ∨ k=4 ∨ 5 ≤ k) with rfl|rfl|h
  · unfold flat; decide
  · unfold flat; decide
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold flat
  apply clear_mass
  rw [line,show 5+x-2=3+x by omega,
    show 2*(5+x)-3=7+2*x by omega,show Nat.factorial 4=24 by decide]
  norm_num [ceiling,rising]
  apply gap (237888+x*(1046688+x*(1344416+x*(596992+x*(113664+x*(9344+x*(256))))))) (by positivity)
  ring

theorem base5 {k : ℕ} (hk : 3 ≤ k) : flat k 5 := by
  rcases (by omega : k=3 ∨ 4 ≤ k) with rfl|h
  · unfold flat; decide
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold flat
  apply clear_mass
  rw [line,show 4+x-2=2+x by omega,
    show 2*(4+x)-3=5+2*x by omega,show Nat.factorial 5=120 by decide]
  norm_num [ceiling,rising]
  apply gap (1838400+x*(8062560+x*(14226816+x*(8678368+x*(2316160+x*(299520+x*(18944+x*(512)))))))) (by positivity)
  ring

end Patterns.Weighted.Recovery
