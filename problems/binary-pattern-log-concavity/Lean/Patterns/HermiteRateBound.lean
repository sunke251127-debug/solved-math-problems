import Patterns.HermiteRateSign

/-!
# Exact loss at the removable point

Two cancellations leave rational functions of a single integer.
The second one includes the first-order contribution of the
boundary correction. This contribution improves the bound.
-/

noncomputable section
namespace Patterns.Weighted.HermiteRate
open Hermite Polynomial

def bound (e : Bool) (r : ℕ) : ℝ :=
  if e then 4*((r:ℝ)+1)*(r+2)/(((r:ℝ)+3)*(r+4)^2)
  else 4*((r:ℝ)+1)/(((r:ℝ)+2)*(r+3))

def peak (e : Bool) : ℝ := if e then 40/147 else 2/3

def runnerUp (e : Bool) : ℝ := if e then 15/56 else 3/5

def top (e : Bool) (r : ℕ) : Prop := if e then r=3 else r=0 ∨ r=1

theorem bound_pos (e : Bool) (r : ℕ) : 0 < bound e r := by
  unfold bound
  split <;> positivity

theorem gap (e : Bool) : 0 < runnerUp e ∧ runnerUp e < peak e := by
  cases e <;> norm_num [runnerUp,peak]

theorem peak_pos (e : Bool) : 0 < peak e := (gap e).1.trans (gap e).2

theorem ratio (e : Bool) (r : ℕ) :
    4 * deficit r / (linear e r)^2 = bound e r := by
  have h₀ := unit_pos (r+3)
  have h₁ : unitMass r = ((r:ℝ)+3)*(r+2)*(r+1)*unitMass (r+3) := by
    have h := lower_mass (r+3) 3 (by omega)
    rw [show r+3-3=r by omega] at h
    rw [h]
    simp only [falling]
    push_cast
    ring
  have h₂ : unitMass (r+1) = ((r:ℝ)+3)*(r+2)*unitMass (r+3) := by
    have h := lower_mass (r+3) 2 (by omega)
    rw [show r+3-2=r+1 by omega] at h
    rw [h]
    simp only [falling]
    push_cast
    ring
  have h₃ : unitMass (r+2) = ((r:ℝ)+3)*unitMass (r+3) := by
    have h := lower_mass (r+3) 1 (by omega)
    rw [show r+3-1=r+2 by omega] at h
    rw [h]
    simp only [falling]
    push_cast
    ring
  cases e
  · change 4 * (unitMass r * unitMass (r+3)) / (unitMass (r+1))^2 =
      4*((r:ℝ)+1)/(((r:ℝ)+2)*(r+3))
    rw [h₁,h₂]
    field_simp
  change 4 * (unitMass r * unitMass (r+3)) /
      (unitMass (r+1) + 2 * unitMass (r+2))^2 =
    4*((r:ℝ)+1)*(r+2)/(((r:ℝ)+3)*(r+4)^2)
  rw [h₁,h₂,h₃,show ((r:ℝ)+3)*(r+2)*unitMass (r+3)+2*(((r:ℝ)+3)*unitMass (r+3)) =
    ((r:ℝ)+3)*(r+4)*unitMass (r+3) by ring]
  field_simp

end Patterns.Weighted.HermiteRate
