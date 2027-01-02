import Patterns.AxisFlowRemoteWidth

/-!
# The small coordinate at a remote contact

In the remote range the two fractional-linear
iterates are close and both are small. Their product
is the coordinate of the first-order comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem remote_coord (hp : 1 ≤ P) (hz : 0 ≤ z) :
    coord P z = 1/(1+4*(z/(P:ℝ)^2)) := by
  have ht : 0 < (P:ℝ)^2 := by positivity
  rw [coord]
  field_simp <;> ring

theorem remote_coordinate (hp : 1 ≤ P) (hz : 0 ≤ z) (ht : 10^32 < z/(P:ℝ)^2) :
    coord P z ≤ 1/10^12 ∧ 1-coord P z=4*(z/(P:ℝ)^2)*coord P z := by
  have hu : 0 < z/(P:ℝ)^2 := by linarith only [ht]
  rw [remote_coord hp hz]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ht]
  field_simp <;> ring

theorem remote_upper (hy : y ∈ Icc (0:ℝ) 1) (hy' : y ≤ 1/10^12)
    (hp : P ≤ 54) (hj : 1000000000000000000 ≤ j) (ha : 0 ≤ profile P j y) :
    upper j y ≤ 1/1000 ∧ (j:ℝ)*upper j y ≤ (j:ℝ)*lower j y+1/100000 := by
  have ht : (1000000000000000000:ℝ) ≤ j := by exact_mod_cast hj
  have hn : (P:ℝ) ≤ 54 := by exact_mod_cast hp
  have hh := profile_width hy (by omega : 1 ≤ j) ha
  have hs := width_nonneg hy j
  have hw := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 2) hs
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    have he := mul_le_of_le_one_left hs (upper_mem hy j).2
    linarith only [hw,he,hh,hn,paired hy j,hy']
  apply le_of_mul_le_mul_left _ (by linarith only [ht] : 0 < (j:ℝ))
  linarith only [hh,ht,hn]

end Patterns.Weighted.AxisFlow
