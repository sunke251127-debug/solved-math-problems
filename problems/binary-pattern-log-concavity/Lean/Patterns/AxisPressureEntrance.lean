import Patterns.AxisPressureWindow
import Patterns.AxisPressureElasticity

/-!
# Drop below three hundredths at the first threshold

Take the characteristic roots 23 and −22. The ratio of
the consecutive column combination to the column itself is
less than 46. The derivative identity then controls the drop.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch AxisBand

variable {j : ℕ} {t : ℝ}

theorem entrance_pol (hj : 279 ≤ j) (ho : j%2=1) :
    2 * pol 506 (j+1) - pol 506 j ≤ 46 * pol 506 j := by
  have hs := root_small (by norm_num : (0:ℝ)<22) (by norm_num) hj
  obtain ⟨hb,hc⟩ := root_pair (by norm_num : (0:ℝ)<22) ho
  rw [show (22:ℝ)*(22+1)=506 by norm_num] at hb hc
  rw [hc]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2*22+1)
  rw [mul_left_comm (2*22+1:ℝ) 46,hb,mul_left_comm (2*22+1:ℝ),
    mul_left_comm (46:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hs]

theorem entrance_response (hj : 279 ≤ j) (ho : j%2=1) :
    2025 * response (j/2) 506 ≤ 46 * ((j:ℝ)+1) * loss j 506 := by
  have hp := pol_pos (show (0:ℝ) ≤ 506 by norm_num) j
  have he := velocity_eq (show (0:ℝ)<506 by norm_num) ho
  have hh := mul_le_mul_of_nonneg_left (entrance_pol hj ho)
    (by positivity : 0 ≤ (j:ℝ)+1)
  have hl : 0 ≤ loss j 506 := by unfold loss; positivity
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,mul_le_mul_of_nonneg_right hh hl,mul_nonneg hp.le hl]

theorem entrance (hj : 279 ≤ j) (ho : j%2=1) :
    scale 1 j * ((j:ℝ)+1) * response (j/2) 506 < 3/100 := by
  have ht := square_tail (by norm_num : (22:ℝ) ≤ 22) (by norm_num) hj ho
  rw [show (22:ℝ)*(22+1)=506 by norm_num] at ht
  have hh : 46 * (41/10 * 280^2 * ratioRoot 22 ^ 280) < 2025 * (3/100) := by
    rw [show (280:ℕ) = 70*4 by decide,pow_mul]
    norm_num [ratioRoot]
  have he := mul_le_mul_of_nonneg_left (entrance_response hj ho)
    (by positivity : 0 ≤ (j:ℝ)+1)
  have hx : ((j:ℝ)+1) * response (j/2) 506 < 3/100 := by linarith only [ht,hh,he]
  have hs : scale 1 j ≤ 1 := by
    unfold scale
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [mul_assoc]
  exact (mul_le_of_le_one_left
    (mul_nonneg (by positivity) (response_pos (by norm_num) _).le) hs).trans_lt hx

theorem below_entrance (ht : 0 < t) (hu : t ≤ 506) (hj : 279 ≤ j)
    (ho : j%2=1) : scale 1 j * ((j:ℝ)+1) * response (j/2) t < 3/100 := by
  rcases hu.eq_or_lt with h|h
  · rw [h]
    exact entrance hj ho
  exact (mul_lt_mul_of_pos_left (response_strict ht h _)
    (by unfold scale; positivity)).trans (entrance hj ho)

end Patterns.Weighted.AxisPressure
