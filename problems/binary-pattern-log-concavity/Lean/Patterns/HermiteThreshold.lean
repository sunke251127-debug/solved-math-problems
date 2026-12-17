import Patterns.HermiteSmall
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-! Two sharp threshold polynomials with unique simple positive roots. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

def worst (edge : Bool) : ℕ := if edge then 20 else 7
def lower (edge : Bool) : ℝ := if edge then 61/160 else 62/125
def det (edge : Bool) (m : ℕ) : ℝ[X] := if edge then adjusted m else plain m
def critical (edge : Bool) : ℝ[X] := det edge (worst edge)

variable (edge : Bool)

theorem worst_ge : 3 ≤ worst edge := by cases edge <;> decide

theorem lower_pos : 0 < lower edge := by cases edge <;> norm_num [lower]

theorem at_lower : (critical edge).eval (lower edge) < 0 := by
  cases edge
  · exact plain_at_7
  · exact adjusted_at_20

theorem at_upper : 0 < (critical edge).eval (1/2) := by
  cases edge
  · exact plain_upper
  · exact adjusted_upper

theorem det_tail (m : ℕ) (hm : 3 ≤ m) : positiveTail (det edge m) := by
  cases edge
  · exact plain_tail _ hm
  · exact adjusted_tail _ hm

theorem critical_quadratic : 0 < (critical edge).coeff 2 := by
  cases edge
  · exact plain_quadratic
  · exact adjusted_quadratic

theorem critical_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (critical edge).eval a < (critical edge).eval b :=
  eval_strict (det_tail edge _ (worst_ge edge)) (critical_quadratic edge) ha hab

theorem critical_deriv_pos {a : ℝ} (ha : 0 < a) :
    0 < (derivative (critical edge)).eval a := by
  have ht : positiveTail (critical edge) := det_tail edge _ (worst_ge edge)
  rw [eval_eq_sum_range' (show (derivative (critical edge)).natDegree <
    (derivative (critical edge)).natDegree + 2 by omega)]
  apply Finset.sum_pos'
  · intro i _
    rw [coeff_derivative]
    exact mul_nonneg (mul_nonneg (ht i) (by positivity)) (pow_nonneg ha.le _)
  · refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
    rw [coeff_derivative]
    exact mul_pos (mul_pos (critical_quadratic edge) (by positivity)) (pow_pos ha _)

theorem unique_root :
    ∃! a : ℝ, 0 < a ∧ (critical edge).eval a = 0 := by
  have hl := lower_pos edge
  have hu : lower edge ≤ 1/2 := by cases edge <;> norm_num [lower]
  obtain ⟨a,ha,hr⟩ := intermediate_value_Icc hu (critical edge).continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨(at_lower edge).le,(at_upper edge).le⟩)
  have hp := hl.trans_le ha.1
  refine ⟨a,⟨hp,hr⟩,?_⟩
  rintro b ⟨hb,he⟩
  rcases lt_trichotomy b a with lt | eq | gt
  · have := critical_strict edge hb.le lt
    linarith
  · exact eq
  · have := critical_strict edge hp.le gt
    linarith

def threshold : ℝ := (unique_root edge).exists.choose

theorem threshold_spec :
    lower edge < threshold edge ∧ threshold edge < 1/2 ∧
    (critical edge).eval (threshold edge) = 0 := by
  have hs : 0 < threshold edge ∧ (critical edge).eval (threshold edge) = 0 :=
    (unique_root edge).exists.choose_spec
  have ht : positiveTail (critical edge) := det_tail edge _ (worst_ge edge)
  refine ⟨?_,?_,hs.2⟩
  · by_contra! h
    have := eval_mono ht hs.1.le h
    linarith [at_lower edge, hs.2]
  · by_contra! h
    have := eval_mono ht (by norm_num : (0:ℝ) ≤ 1/2) h
    linarith [at_upper edge, hs.2]

end Patterns.Hermite
