import Patterns.AxisFlowSpread

/-!
# A variance estimate stable under mixtures

The individual means lie in [l,u]. The upper bound is
tested at their common midpoint. Nonnegativity is tested
at every possible center. All four tests are linear.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {ι : Type*} {f g : ℕ → ℝ} {s : ℕ} {l u v z : ℝ}

structure Panel (s : ℕ) (l u v : ℝ) (f : ℕ → ℝ) : Prop where
  lo : l*f s ≤ firstMoment f s
  hi : firstMoment f s ≤ u*f s
  nn : ∀ x, 0 ≤ around f s x
  cap : around f s ((l+u)/2) ≤ v*f s

theorem Panel.merge (hf : Panel s l u v f) (hg : Panel s l u v g) :
    Panel s l u v (f+g) := by
  have he : firstMoment (f+g) s = firstMoment f s + firstMoment g s := by
    simp only [firstMoment,Pi.add_apply,mul_add]
  have ha (x : ℝ) : around (f+g) s x = around f s x + around g s x := by
    simp only [around,firstMoment,Pi.add_apply]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [he,Pi.add_apply,mul_add]
    exact add_le_add hf.lo hg.lo
  · rw [he,Pi.add_apply,mul_add]
    exact add_le_add hf.hi hg.hi
  · intro x
    rw [ha]
    exact add_nonneg (hf.nn _) (hg.nn _)
  rw [ha,Pi.add_apply,mul_add]
  exact add_le_add hf.cap hg.cap

theorem Panel.times (hf : Panel s l u v f) (hz : 0 ≤ z) :
    Panel s l u v (z • f) := by
  have he : firstMoment (z • f) s = z*firstMoment f s := by
    rw [firstMoment,Pi.smul_apply,smul_eq_mul,mul_left_comm,firstMoment]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hf.lo hz
  · rw [he,Pi.smul_apply,smul_eq_mul,mul_left_comm u z]
    exact mul_le_mul_of_nonneg_left hf.hi hz
  · intro x
    rw [around_scale]
    exact mul_nonneg hz (hf.nn x)
  rw [around_scale,Pi.smul_apply,smul_eq_mul,mul_left_comm v z]
  exact mul_le_mul_of_nonneg_left hf.cap hz

theorem panel_sum (A : Finset ι) (F : ι → ℕ → ℝ) (h : ∀ i ∈ A, Panel s l u v (F i)) :
    Panel s l u v (∑ i ∈ A, F i) := by
  have he : firstMoment (∑ i ∈ A, F i) s = ∑ i ∈ A, firstMoment (F i) s := by
    simp only [firstMoment,sum_apply,mul_sum]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he,sum_apply,mul_sum]
    exact sum_le_sum fun i hi => (h i hi).lo
  · rw [he,sum_apply,mul_sum]
    exact sum_le_sum fun i hi => (h i hi).hi
  · intro x
    rw [around_sum]
    exact sum_nonneg fun i hi => (h i hi).nn x
  rw [around_sum,sum_apply,mul_sum]
  exact sum_le_sum fun i hi => (h i hi).cap

end Patterns.Weighted.AxisFlow
