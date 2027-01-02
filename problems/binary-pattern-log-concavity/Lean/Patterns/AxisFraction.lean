import Patterns.EventualMoment
import Mathlib.Topology.Order.IntermediateValue

/-!
# An order proof for the first correction

Set y = p²/(p² + 4z). Iterating a ↦ (y + a)/(1 + a) from y and from
1 gives the two parity branches of the normalized mass ratio. Their
difference contracts by (1-y)/((1+a)(1+b)). This proves monotonicity
on the closed unit interval, including the infinite-activity endpoint.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set

def step (y a : ℝ) : ℝ := (y + a) / (1 + a)

def lower : ℕ → ℝ → ℝ
  | 0, y => y
  | i+1, y => step y (lower i y)

def upper : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i+1, y => step y (upper i y)

variable {u v a b : ℝ}

private theorem step_mem (hu : u ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) :
    step u a ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (add_nonneg hu.1 ha) (by positivity),
    (div_le_one (by positivity)).mpr (add_le_add_left hu.2 _)⟩

theorem lower_mem (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) : lower i u ∈ Icc (0 : ℝ) 1 := by
  induction i with
  | zero => exact hu
  | succ i ih => exact step_mem hu ih.1

theorem upper_mem (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) : upper i u ∈ Icc (0 : ℝ) 1 := by
  induction i with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ i ih => exact step_mem hu ih.1

theorem upper_pos (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) : 0 < upper i u := by
  induction i with
  | zero => exact one_pos
  | succ i ih => exact div_pos (add_pos_of_nonneg_of_pos hu.1 ih) (by positivity)

theorem paired (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) : lower i u * upper i u = u := by
  induction i with
  | zero => simp [lower, upper]
  | succ i ih =>
    have ha := (lower_mem hu i).1
    have hb := (upper_mem hu i).1
    rw [lower, upper, step, step]
    field_simp
    linear_combination (1-u)*ih

private theorem step_strict (hv : v ≤ 1) (h : u < v) (ha : 0 ≤ a) (hab : a ≤ b) :
    step u a < step v b := by
  have hb := ha.trans hab
  apply (div_lt_div_iff₀ (by positivity : 0 < 1+a) (by positivity : 0 < 1+b)).mpr
  linarith only [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+b),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hab)]

theorem lower_strict (i : ℕ) : StrictMonoOn (lower i) (Icc 0 1) := by
  intro u hu v hv h
  induction i with
  | zero => exact h
  | succ i ih => exact step_strict hv.2 h (lower_mem hu i).1 ih.le

theorem upper_mono (i : ℕ) : MonotoneOn (upper i) (Icc 0 1) := by
  intro u hu v hv h
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (step_strict hv.2 hlt (upper_mem hu i).1 ih).le

theorem upper_strict (i : ℕ) : StrictMonoOn (upper (i+1)) (Icc 0 1) := by
  intro u hu v hv h
  exact step_strict hv.2 h (upper_mem hu i).1 (upper_mono i hu hv h.le)

theorem lower_continuous (i : ℕ) : ContinuousOn (lower i) (Icc 0 1) := by
  induction i with
  | zero => exact continuousOn_id
  | succ i ih =>
    exact (continuousOn_id.add ih).div (continuousOn_const.add ih)
      (fun _ hu => (add_pos_of_pos_of_nonneg one_pos (lower_mem hu i).1).ne')

theorem upper_continuous (i : ℕ) : ContinuousOn (upper i) (Icc 0 1) := by
  induction i with
  | zero => exact continuousOn_const
  | succ i ih =>
    exact (continuousOn_id.add ih).div (continuousOn_const.add ih)
      (fun _ hu => (add_pos_of_pos_of_nonneg one_pos (upper_mem hu i).1).ne')

theorem lower_zero (i : ℕ) : lower i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [lower, step, ih]

theorem upper_zero (i : ℕ) : upper i 0 = 1 / ((i : ℝ)+1) := by
  induction i with
  | zero => simp [upper]
  | succ i ih =>
    rw [upper, step, ih, Nat.cast_succ]
    field_simp
    ring

theorem lower_one (i : ℕ) : lower i 1 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => norm_num [lower, step, ih]

theorem upper_one (i : ℕ) : upper i 1 = 1 := by
  simpa [lower_one] using paired (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) i

/-- The two rays of the same fractional linear map contract at each step. -/
theorem width_step (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    upper (i+1) u - lower (i+1) u =
      (1-u) * (upper i u - lower i u) / ((1+upper i u)*(1+lower i u)) := by
  have ha := (lower_mem hu i).1
  have hb := (upper_mem hu i).1
  rw [upper,lower,step,step]
  field_simp
  ring

theorem width_nonneg (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) : 0 ≤ upper i u - lower i u := by
  induction i with
  | zero => exact sub_nonneg.mpr hu.2
  | succ i ih =>
    rw [width_step hu]
    have ha := (lower_mem hu i).1
    have hb := (upper_mem hu i).1
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) ih) (by positivity)

theorem width_anti (i : ℕ) : AntitoneOn (fun y => upper i y - lower i y) (Icc 0 1) := by
  intro u hu v hv h
  induction i with
  | zero => exact sub_le_sub_left h 1
  | succ i ih =>
    dsimp only
    rw [width_step hu, width_step hv]
    have ha := (lower_mem hu i).1
    have hb := (upper_mem hu i).1
    exact div_le_div₀
      (mul_nonneg (sub_nonneg.mpr hu.2) (width_nonneg hu i))
      (mul_le_mul (sub_le_sub_left h _) ih (width_nonneg hv i) (sub_nonneg.mpr hu.2))
      (by positivity)
      (mul_le_mul (add_le_add le_rfl (upper_mono i hu hv h))
        (add_le_add le_rfl ((lower_strict i).monotoneOn hu hv h))
        (by positivity) (by have := (upper_mem hv i).1; positivity))

theorem left_difference (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    upper (i+1) u - lower i u = (upper i u - lower i u)/(1+upper i u) := by
  have hb := upper_pos hu i
  rw [upper, step]
  field_simp
  linarith only [paired hu i]

theorem right_difference (hu : u ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    upper i u - lower (i+1) u = (upper i u - lower i u)/(1+lower i u) := by
  have ha := (lower_mem hu i).1
  rw [lower, step]
  field_simp
  linarith only [paired hu i]

theorem left_anti (i : ℕ) :
    AntitoneOn (fun y => upper (i+1) y - lower i y) (Icc 0 1) := by
  intro u hu v hv h
  dsimp only
  rw [left_difference hu, left_difference hv]
  have hb := upper_pos hu i
  exact div_le_div₀ (width_nonneg hu i) (width_anti i hu hv h) (by positivity)
    (add_le_add le_rfl (upper_mono i hu hv h))

theorem right_anti (i : ℕ) :
    AntitoneOn (fun y => upper i y - lower (i+1) y) (Icc 0 1) := by
  intro u hu v hv h
  dsimp only
  rw [right_difference hu, right_difference hv]
  have ha := (lower_mem hu i).1
  exact div_le_div₀ (width_nonneg hu i) (width_anti i hu hv h) (by positivity)
    (add_le_add le_rfl ((lower_strict i).monotoneOn hu hv h))

end Patterns.Weighted.Axis
