import Patterns.AxisCurvature

/-!
# From discrete curvature to the root comparison

The multiplier v + D is positive. After rescaling the coefficient,
ordinary convexity on the integer lattice excludes an intermediate
zero between two nonpositive values. This includes nonconsecutive scores.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set Filter

namespace Curve

variable {y : ℝ}

private theorem scale_eq (hy : y ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    (v y (j+1)+D y (j+1)) * (upper j y-v y (j+1)) = 1-v y (j+1)^2 := by
  have he : v y (j+1)*upper j y = y := paired ⟨hy.1.le,hy.2.le⟩ j
  have hn := sub_pos.mpr (v_sq hy (j+1))
  unfold D
  field_simp
  linear_combination (1-v y (j+1)^2)*he

private theorem scale_next (hy : y ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    (v y (j+1)+D y (j+1)) * (upper j y-lower (j+1) y) = 1-v y (j+1) := by
  rw [right_difference ⟨hy.1.le,hy.2.le⟩ j, ← mul_div_assoc]
  change (v y (j+1)+D y (j+1)) * (upper j y-v y (j+1)) / (1+v y (j+1)) = _
  rw [scale_eq hy j,div_eq_iff (by have := v_nonneg hy (j+1); positivity)]
  ring

private theorem scale_prev (hy : y ∈ Ioo (0:ℝ) 1) {j : ℕ} (hj : 1 ≤ j) :
    (v y (j+1)+D y (j+1)) * (upper j y-lower (j-1) y) = 1+v y (j+1) := by
  have he : v y (j+1)*upper j y = y := paired ⟨hy.1.le,hy.2.le⟩ j
  have hv : lower (j-1) y = v y j := by cases j <;> first | rfl | omega
  rw [hv]
  have hd : (upper j y - v y j) * (1-v y (j+1)) = upper j y - v y (j+1) := by
    have h := (eq_div_iff (sub_pos.mpr (v_lt hy _)).ne').mp (v_prev hy j)
    linarith only [h,he]
  apply mul_right_cancel₀ (sub_pos.mpr (v_lt hy (j+1))).ne'
  rw [mul_assoc,hd,scale_eq hy j]
  ring

theorem rescale (P : ℕ) (hy : y ∈ Ioo (0:ℝ) 1) {j : ℕ} (hj : 1 ≤ j) :
    (v y (j+1)+D y (j+1)) * profile P j y = ((j:ℝ)+1) * test P y (j+1) := by
  have hu : (v y (j+1)+D y (j+1)) * upper j y = 1+C y (j+1) := by
    unfold C
    linarith only [scale_eq hy j]
  unfold profile test H
  push_cast
  rw [mul_sub,mul_add,hu,← mul_div_assoc,
    mul_add _ (((j:ℝ)+2)^2 * _) _,
    mul_left_comm _ (((j:ℝ)+2)^2), scale_next hy j,
    mul_left_comm _ ((j:ℝ)^2),scale_prev hy hj]
  field_simp
  ring

theorem sign (P : ℕ) (hy : y ∈ Ioo (0:ℝ) 1) {j : ℕ} (hj : 1 ≤ j) :
    (profile P j y ≤ 0 ↔ test P y (j+1) ≤ 0) ∧
    (profile P j y < 0 ↔ test P y (j+1) < 0) := by
  have hd := add_pos_of_pos_of_nonneg ((v_nonneg hy j).trans_lt (v_inc hy j).1) (D_nn hy (j+1))
  have hm : 0 < (j:ℝ)+1 := by positivity
  have he := rescale P hy hj
  constructor
  · rw [← mul_le_mul_iff_right₀ hd,he,mul_zero,← mul_zero ((j:ℝ)+1),mul_le_mul_iff_right₀ hm,mul_zero]
  · rw [← mul_lt_mul_iff_right₀ hd,he,mul_zero,← mul_zero ((j:ℝ)+1),mul_lt_mul_iff_right₀ hm,mul_zero]

end Curve

variable {P i j k : ℕ} {z : ℝ}

theorem coord_interior (hp : 1 ≤ P) (hz : 0 < z) : coord P z ∈ Ioo (0:ℝ) 1 := by
  refine ⟨coord_pos hp hz.le,?_⟩
  rw [coord,div_lt_one (by positivity)]
  linarith

/-- A strict three-point comparison at a common activity. -/
theorem middle_neg (hp : 1 ≤ P) (hi : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (hz : 0 < z) (ha : firstCoeff P i z ≤ 0) (hb : firstCoeff P k z ≤ 0) :
    firstCoeff P j z < 0 := by
  have hy := coord_interior hp hz
  have hpos := mul_pos hy.1 (sub_pos.mpr hy.2)
  have h : 0 < 2*coord P z*(1-coord P z)/3 := by linarith only [hpos]
  exact (Curve.sign P hy (show 1 ≤ j by omega)).2.mpr (Curve.between
    (fun n hn => h.trans_le (Curve.curvature hp hy n hn)) (by omega : 1 ≤ i+1)
    (by omega : i+1 < j+1) (by omega : j+1 < k+1) ((Curve.sign P hy hi).1.mp ha)
    ((Curve.sign P hy (by omega : 1 ≤ k)).1.mp hb))

/-- For a bounded activity range only finitely many scores can reach
their first-correction root. -/
theorem high_scores (hp : 1 ≤ P) (hz : 0 ≤ z) :
    ∀ᶠ j in atTop, ∀ w ∈ Icc (0:ℝ) z, 0 < firstCoeff P j w := by
  rcases hz.eq_or_lt with rfl|hz
  · filter_upwards with j w hw
    rw [show w = 0 from le_antisymm hw.2 hw.1, coeff_zero hp]
    positivity
  have hy := coord_interior hp hz
  have hpos := mul_pos hy.1 (sub_pos.mpr hy.2)
  have hc : 0 < 2*coord P z*(1-coord P z)/3 := by linarith only [hpos]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Curve.eventually_pos hc (Curve.curvature hp hy))
  filter_upwards [eventually_ge_atTop (N+1)] with j hj w hw
  have hs : 1 ≤ j := by omega
  have ha : 0 < firstCoeff P j z :=
    lt_of_not_ge fun he => (hN (j+1) (by omega)).not_ge ((Curve.sign P hy hs).1.mp he)
  exact ha.trans_le ((coeff_strict hp hs).antitoneOn hw.1 hz.le hw.2)

end Patterns.Weighted.Axis
