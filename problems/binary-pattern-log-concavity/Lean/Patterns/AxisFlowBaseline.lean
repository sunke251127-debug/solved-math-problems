import Patterns.AxisFlowMonomers

/-!
# Mean increments before conditioning on the length

A single consumes (p+1)/2 on average. A double
consumes p but skips the previous increment. The
initial additional choice may have zero consumption.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem lead_pos (m : Model Z) (i : ℕ) : 0 < lead m i :=
  div_pos (mul_pos (zero_lt_one.trans_le m.hp) (mass_pos m i)) (mass_pos m (i+1))

theorem lead_mul (m : Model Z) (i : ℕ) :
    lead m i*mass m (i+1) = m.p*mass m i :=
  div_mul_cancel₀ _ (mass_pos m _).ne'

theorem tail_mul (m : Model Z) (i : ℕ) :
    (1-lead m (i+1))*mass m (i+2) = m.z*mass m i := by
  rw [sub_mul,one_mul,lead_mul m (i+1),mass.eq_3]
  ring

theorem lead_le (m : Model Z) (i : ℕ) : lead m i ≤ 1 := by
  cases i with
  | zero =>
    rw [lead,div_le_iff₀ (mass_pos m _),mass.eq_1,mass.eq_2,one_mul,mul_one]
    exact le_add_of_nonneg_right m.hb
  | succ i =>
    have h : 0 ≤ (1-lead m (i+1))*mass m (i+2) := by
      rw [tail_mul]
      exact mul_nonneg m.hz (mass_pos m _).le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (mass_pos m _))

theorem mean_cost_mul (m : Model Z) (i : ℕ) : meanCost m i*mass m i = Eventual.cost m i :=
  div_mul_cancel₀ _ (mass_pos m _).ne'

theorem baseline_start (m : Model Z) :
    baseline m 0 = m.p*(m.p+1)/2/(m.p+m.boundary) := by
  simp [baseline,meanCost,Eventual.cost,mass]

theorem baseline_step (m : Model Z) (i : ℕ) :
    baseline m (i+1) =
      lead m (i+1)*((m.p+1)/2)+(1-lead m (i+1))*(m.p-baseline m i) := by
  apply mul_right_cancel₀ (mass_pos m (i+2)).ne'
  have he := mean_cost_mul m (i+2)
  rw [Eventual.cost.eq_3,← mean_cost_mul m (i+1),← mean_cost_mul m i] at he
  have hh := congrArg (fun t => t*((m.p+1)/2)) (lead_mul m (i+1))
  have ht := congrArg (fun t => t*(m.p-meanCost m (i+1)+meanCost m i)) (tail_mul m i)
  have hu := congrArg (fun t => t*meanCost m (i+1)) (mass.eq_3 m i)
  unfold baseline
  linarith only [he,hh,ht,hu]

end Patterns.Weighted.AxisFlow
