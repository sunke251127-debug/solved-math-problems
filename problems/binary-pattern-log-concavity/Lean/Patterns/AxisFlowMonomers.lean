import Patterns.AxisRatio
import Patterns.AxisFlowReduced

/-!
# The mean number of single steps at full mass

Twice the consumption in excess of half the slot
budget counts single steps if the boundary vanishes.
The unnormalized statistic satisfies a two-step
recursion valid even with a boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

def bare (m : Model Z) : Model Z := { m with boundary := 0, hb := le_rfl }

def monoMass (m : Model Z) (i : ℕ) : ℝ :=
  2*Eventual.cost m i - (i:ℝ)*m.p*mass m i

def monomers (m : Model Z) (i : ℕ) := monoMass m i / mass m i

def baseline (m : Model Z) (i : ℕ) := meanCost m (i+1) - meanCost m i

def lead (m : Model Z) (i : ℕ) := m.p*mass m i/mass m (i+1)

def scaleLoss (m : Model Z) (i : ℕ) := loss i (m.z/m.p^2)

def premium (m : Model Z) (i : ℕ) := monomers m i*scaleLoss m i/(1+scaleLoss m i)

theorem monoMass_zero (m : Model Z) : monoMass m 0 = 0 := by simp [monoMass,Eventual.cost]

theorem monoMass_one (m : Model Z) (hb : m.boundary = 0) : monoMass m 1 = m.p := by
  simp [monoMass,Eventual.cost,mass,hb]
  <;> ring

theorem monoMass_step (m : Model Z) (i : ℕ) :
    monoMass m (i+2) = m.p*(monoMass m (i+1)+mass m (i+1)) + m.z*monoMass m i := by
  unfold monoMass
  rw [Eventual.cost.eq_3,mass.eq_3]
  push_cast
  ring

theorem monoMass_nonneg (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    0 ≤ monoMass m i := by
  have hh := zero_lt_one.trans_le m.hp
  induction i using Nat.twoStepInduction with
  | zero => exact (monoMass_zero m).ge
  | one => rw [monoMass_one m hb]; exact hh.le
  | more i ih ih' =>
    rw [monoMass_step]
    exact add_nonneg (mul_nonneg hh.le (add_nonneg ih' (mass_pos m _).le)) (mul_nonneg m.hz ih)

theorem monomers_mul (m : Model Z) (i : ℕ) : monomers m i*mass m i = monoMass m i :=
  div_mul_cancel₀ _ (mass_pos m i).ne'

theorem monomers_mean (m : Model Z) (i : ℕ) :
    monomers m i = 2*meanCost m i - (i:ℝ)*m.p := by
  rw [monomers,monoMass,meanCost,sub_div,mul_div_assoc,
    mul_div_cancel_right₀ _ (mass_pos m i).ne']

theorem monomers_ratio (m : Model Z) (hb : m.boundary = 0) (i : ℕ) :
    monomers m i = ((i:ℝ)+1)*Eventual.x m i - Eventual.y m := by
  rw [monomers_mean,mean_formula m hb]
  ring

theorem baseline_diff (m : Model Z) (i : ℕ) :
    2*baseline m i = m.p + monomers m (i+1) - monomers m i := by
  rw [baseline,monomers_mean,monomers_mean,Nat.cast_succ]
  ring

end Patterns.Weighted.AxisFlow
