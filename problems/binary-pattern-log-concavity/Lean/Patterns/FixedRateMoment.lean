import Mathlib.Topology.Order.IntermediateValue
import Patterns.FixedRateEndpoint

/-!
# An interior zero of the moment polynomial

For the shape of width P use m=P−2. The polynomial
has opposite signs at zero and one. No differentiability
hypothesis is needed to find a root.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate
open Finset

variable {P : ℕ} {u : ℝ}

def moment (P m : ℕ) (u : ℝ) :=
  ∑ i ∈ range P, (2*(i:ℝ)-m)*u^i

def objective (P : ℕ) (u : ℝ) := 4*u^(P-2)/(geometric P u)^2

theorem geometric_pos (hp : 1 ≤ P) (hu : 0 ≤ u) : 0 < geometric P u := by
  refine sum_pos' (fun i _ => pow_nonneg hu i) ⟨0,mem_range.mpr hp,?_⟩
  rw [pow_zero]
  exact zero_lt_one

theorem moment_continuous (P m : ℕ) : Continuous (moment P m) := by
  unfold moment
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_id.pow i)

theorem moment_zero (hp : 1 ≤ P) (m : ℕ) : moment P m 0 = -(m:ℝ) := by
  rw [moment,sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp
  intro i _ hi
  rw [zero_pow hi,mul_zero]

theorem moment_one (P m : ℕ) : moment P m 1 = (P:ℝ)*(P-1-m) := by
  induction P with
  | zero => simp [moment]
  | succ P ih =>
    unfold moment at ih ⊢
    rw [sum_range_succ,ih,one_pow,Nat.cast_succ]
    ring

theorem moment_root (hp : 3 ≤ P) :
    ∃ u ∈ Set.Ioo (0:ℝ) 1, moment P (P-2) u=0 := by
  have h₀ : moment P (P-2) 0 < 0 := by
    rw [moment_zero (by omega)]
    have : 0 < ((P-2:ℕ):ℝ) := by exact_mod_cast (show 0 < P-2 by omega)
    exact neg_neg_of_pos this
  have h₁ : 0 < moment P (P-2) 1 := by
    rw [moment_one,Nat.cast_sub (by omega : 2 ≤ P),Nat.cast_ofNat]
    have : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
    exact mul_pos this (by linarith)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one (moment_continuous P (P-2)).continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h₀.le,h₁.le⟩)
  refine ⟨u,⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩,he⟩
  · intro h
    rw [← h] at he
    exact h₀.ne he
  intro h
  rw [h] at he
  exact h₁.ne' he

end Patterns.Weighted.FixedRate
