import Patterns.RecoveryWays

/-!
# A uniform bound for the two short-row remainders

After removing the tiling multiplicities, b=2 and b=3 are the
only initial cases. From b=3 onward the ratio can only decrease.
The second estimate retains an extra power of the score.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Recovery

variable {T b : ℕ}

def cost (T : ℕ) := (T+3)*(T+5)*(T-3)^2

theorem two (ht : 5 ≤ T) : cost T*2*(2-1) < 4*Recovery.mass T 2 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ht
  apply clear_mass
  rw [cost,show 5+x-3=2+x by omega,show Nat.factorial 2=2 by decide]
  norm_num [rising]
  apply Recovery.gap (5776+x*(2800+x*(388+16*x))) (by positivity)
  ring

theorem three (ht : 5 ≤ T) : cost T*3*(3-1) < 4*Recovery.mass T 3 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ht
  apply clear_mass
  rw [cost,show 5+x-3=2+x by omega,show Nat.factorial 3=6 by decide]
  norm_num [rising]
  apply Recovery.gap (44928+x*(27888+x*(6848+x*(1052+x*(100+4*x))))) (by positivity)
  ring

theorem step_mass (ht : 5 ≤ T) (hb : 3 ≤ b) :
    (b+1)^2 ≤ (b-1)*(T+b+1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show 3+x-1=2+x by omega]
  calc
    _ ≤ (3+x+1)^2+(2+3*x) := Nat.le_add_right _ _
    _ = (2+x)*(5+(3+x)+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem propagate_mass {A B : ℕ} (ht : 5 ≤ T)
    (h : A*3*(3-1) < B*Recovery.mass T 3) (hb : 3 ≤ b) :
    A*b*(b-1) < B*Recovery.mass T b := by
  induction b,hb using Nat.le_induction with
  | base => exact h
  | succ b hb ih =>
    apply cancel_right (d:=b+1)
    rw [Nat.add_sub_cancel]
    calc
      _ = A*b*(b+1)^2 := by ring
      _ ≤ A*b*((b-1)*(T+b+1)) := Nat.mul_le_mul_left _ (step_mass ht hb)
      _ = A*b*(b-1)*(T+b+1) := (Nat.mul_assoc _ _ _).symm
      _ < B*Recovery.mass T b*(T+b+1) := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ = _ := by rw [Nat.mul_assoc B,← Recovery.mass_step,Nat.mul_assoc B (Recovery.mass T (b+1))]

theorem mass_bound (ht : 5 ≤ T) (hb : 2 ≤ b) :
    cost T*b*(b-1) < 4*Recovery.mass T b := by
  rcases eq_or_lt_of_le hb with h|h
  · subst b
    exact two ht
  exact propagate_mass ht (three ht) (by omega)

theorem mass_decay (ht : 5 ≤ T) (hb : 3 ≤ b) :
    (T+3)*cost T*b*(b-1) < 36*Recovery.mass T b := by
  apply propagate_mass ht _ hb
  have he := Nat.mul_lt_mul_of_pos_right (two ht) (show 0 < 3*(T+2+1) by positivity)
  have hh := Recovery.mass_step T 2
  change Recovery.mass T 3*3 = Recovery.mass T 2*(T+2+1) at hh
  calc
    _ = cost T*2*(2-1)*(3*(T+2+1)) := by norm_num <;> ring
    _ < 4*Recovery.mass T 2*(3*(T+2+1)) := he
    _ = 12*(Recovery.mass T 2*(T+2+1)) := by ring
    _ = _ := by rw [← hh]; ring

end Patterns.Weighted.FixedRate
