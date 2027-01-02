import Patterns.AxisRoot

/-!
# Monotone branches as the score increases

The two branches of the rational recurrence move
toward each other. The difference across a step
controls the movement of each endpoint.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Set

variable {P K p r s j n i : ℕ} {u v x y a b z : ℝ}

theorem lower_rises (hy : y ∈ Icc (0:ℝ) 1) (i : ℕ) : lower i y ≤ lower (i+1) y := by
  have ha := (lower_mem hy i).1
  have he := mul_nonneg ha (width_nonneg hy i)
  rw [lower,step,le_div_iff₀ (by positivity)]
  linarith only [he,paired hy i]

theorem upper_falls (hy : y ∈ Icc (0:ℝ) 1) (i : ℕ) : upper (i+1) y ≤ upper i y := by
  have ha := (upper_mem hy i).1
  have he := mul_nonneg ha (width_nonneg hy i)
  rw [upper,step,div_le_iff₀ (by positivity)]
  linarith only [he,paired hy i]

theorem above_next (hy : y ∈ Icc (0:ℝ) 1) (i : ℕ) : lower (i+1) y ≤ upper i y :=
  (sub_nonneg.mp (width_nonneg hy (i+1))).trans (upper_falls hy i)

theorem below_next (hy : y ∈ Icc (0:ℝ) 1) (i : ℕ) : lower i y ≤ upper (i+1) y :=
  (lower_rises hy i).trans (sub_nonneg.mp (width_nonneg hy (i+1)))

theorem falls_by (hy : y ∈ Icc (0:ℝ) 1) (i : ℕ) :
    upper i y - upper (i+1) y ≤ upper (i+1) y - lower i y := by
  have h := left_difference hy i
  have ha := upper_pos hy i
  have he := (eq_div_iff (by positivity)).mp h
  linarith only [he,mul_le_of_le_one_left (sub_nonneg.mpr (below_next hy i)) (upper_mem hy i).2]

theorem profile_width (hy : y ∈ Icc (0:ℝ) 1) (hj : 1 ≤ j)
    (hp : 0 ≤ profile p j y) :
    (j:ℝ)^2 * (upper j y - lower j y) ≤ 2*((p:ℝ)+2) := by
  have hb := lower_rises hy (j-1)
  rw [Nat.sub_add_cancel hj] at hb
  unfold profile at hp
  linarith only [hp,(upper_mem hy j).2,mul_le_mul_of_nonneg_left hb (sq_nonneg (j:ℝ)),
    mul_nonneg (sq_nonneg ((j:ℝ)+2)) (sub_nonneg.mpr (above_next hy j))]

end Patterns.Weighted.AxisFlow
