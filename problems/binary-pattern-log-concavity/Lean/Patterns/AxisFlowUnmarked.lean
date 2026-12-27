import Patterns.AxisFlowMonomers

/-!
# Monomer count in the odd rows

Every odd row uses at least one single step.
Cassini has a numerator independent of the single
weight, which cancels its derivative exactly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem odd_singles (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    mass m (2*i+1) ≤ monoMass m (2*i+1) := by
  induction i with
  | zero => simp [monoMass_one m hb,mass,hb]
  | succ i ih =>
    rw [show 2*(i+1)+1=2*i+1+2 by omega,monoMass_step,mass.eq_3]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (monoMass_nonneg m hb _)) (zero_lt_one.trans_le m.hp).le)
      (mul_le_mul_of_nonneg_left ih m.hz)

theorem odd_monomers (m : Model Z) (hb : m.boundary = 0) (ho : r%2=1) :
    1 ≤ monomers m r := by
  rw [monomers,le_div_iff₀ (mass_pos m _),one_mul,← show 2*(r/2)+1=r by omega]
  exact odd_singles m hb _

theorem monoMass_cassini (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    monoMass m i*mass m (i+2)+mass m i*monoMass m (i+2) =
      2*monoMass m (i+1)*mass m (i+1) := by
  induction i with
  | zero =>
    rw [monoMass_zero,monoMass_step,monoMass_one m hb,monoMass_zero,mass.eq_1,mass.eq_2,hb]
    ring
  | succ i ih =>
    change monoMass m (i+1)*mass m (i+3)+mass m (i+1)*monoMass m (i+3) =
      2*monoMass m (i+2)*mass m (i+2)
    rw [mass.eq_3 m (i+1),monoMass_step m (i+1)]
    rw [mass.eq_3 m i,monoMass_step m i] at ih ⊢
    linear_combination -m.z * ih

end Patterns.Weighted.AxisFlow
