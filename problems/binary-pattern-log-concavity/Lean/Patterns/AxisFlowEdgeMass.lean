import Patterns.AxisFlowBaseline

/-!
# Removing the optional initial edge

For positive slot count, the edge contributes
exactly one copy of the previous unmarked row
times the edge weight. It contributes no length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem bare_mass (m : Model Z) (i : ℕ) :
    mass m (i+1) = mass (bare m) (i+1)+m.boundary*mass (bare m) i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [mass,bare]
  | one => simp [mass,bare]; ring
  | more i ih ih' =>
    rw [mass.eq_3 m (i+1),ih,ih',mass.eq_3 (bare m) (i+1),mass.eq_3 (bare m) i]
    simp only [bare]
    ring

theorem bare_cost (m : Model Z) (i : ℕ) :
    Eventual.cost m (i+1) =
      Eventual.cost (bare m) (i+1)+m.boundary*Eventual.cost (bare m) i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [Eventual.cost,bare]
  | one => simp [Eventual.cost,bare,mass]; ring
  | more i ih ih' =>
    rw [Eventual.cost.eq_3 m (i+1),ih,ih',bare_mass m (i+1),bare_mass m i,
      Eventual.cost.eq_3 (bare m) (i+1),Eventual.cost.eq_3 (bare m) i,
      mass.eq_3 (bare m) i]
    simp only [bare]
    ring

def edgeShare (m : Model Z) (i : ℕ) :=
  m.boundary*mass (bare m) i / mass m (i+1)

theorem edge_mul (m : Model Z) (i : ℕ) :
    edgeShare m i*mass m (i+1) = m.boundary*mass (bare m) i :=
  div_mul_cancel₀ _ (mass_pos m (i+1)).ne'

theorem bare_mean (m : Model Z) (i : ℕ) :
    meanCost m (i+1) = meanCost (bare m) (i+1)-edgeShare m i*baseline (bare m) i := by
  apply mul_right_cancel₀ (mass_pos m (i+1)).ne'
  rw [mean_cost_mul,bare_cost,sub_mul,mul_right_comm (edgeShare m i),edge_mul,
    bare_mass,baseline,← mean_cost_mul (bare m) i,← mean_cost_mul (bare m) (i+1)]
  ring

end Patterns.Weighted.AxisFlow
