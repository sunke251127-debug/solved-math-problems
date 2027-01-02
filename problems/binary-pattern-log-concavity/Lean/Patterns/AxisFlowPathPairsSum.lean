import Patterns.AxisFlowPathPairsAngles

/-!
# Two parameters at opposite ends

The cosine addition identity gives a bound of five on the sum. An unpaired middle parameter costs at most two, and the smallest even-path parameter at most one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

theorem cosine (n i : ℕ) : value n i=2+2*cos (2*angle n i) := by
  rw [value,cos_two_mul]
  ring

theorem pair_bound (hi : 1 ≤ i) (hu : i ≤ j) (hj : j ≤ n/2)
    (hs : n ≤ 2*(i+j)) (he : n ≤ 5 → n+1 ≤ 2*(i+j)) :
    value n i+value n j ≤ 5 := by
  have h₁ := angle_half (hi:=hu.trans hj)
  have h₂ := angle_half hj
  have hd : 0 ≤ cos (angle n i-angle n j) := by
    apply cos_nonneg_of_mem_Icc
    constructor <;>
      linarith only [h₁,h₂,angle_pos hi n,angle_pos (hi.trans hu) n]
  have ht := cos_add_cos (2*angle n i) (2*angle n j)
  rw [show (2*angle n i+2*angle n j)/2=angle n (i+j) by rw [← angle_add]; ring,
    show (2*angle n i-2*angle n j)/2=angle n i-angle n j by ring] at ht
  rw [cosine,cosine]
  linarith only [ht,mul_le_mul_of_nonneg_right (scale_pair hu hj hs he) hd,
    cos_le_one (angle n i-angle n j)]

theorem middle (hi : i ≤ n/2) (he : n+1 ≤ 4*i) : value n i ≤ 2 := by
  have h : π/2 ≤ 2*angle n i := by
    rw [angle,← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (show (n:ℝ)+1 ≤ 4*i by exact_mod_cast he) pi_pos.le]
  rw [cosine]
  linarith only [cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (show 2*angle n i ≤ π by linarith only [angle_half hi]) h,cos_pi_div_two]

theorem last (hm : 1 ≤ m) : value (2*m) m ≤ 1 := by
  have h : π/3 ≤ angle (2*m) m := by
    rw [angle,div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m by exact_mod_cast hm) pi_pos.le]
  have hu : m ≤ 2*m/2 := by omega
  have hh := cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (show angle (2*m) m ≤ π by linarith only [angle_half hu,pi_pos]) h
  rw [value]
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (cos_pos hm hu).le)
    (by linarith only [hh,cos_pi_div_three] : 2*cos (angle (2*m) m) ≤ 1) 2).trans_eq (one_pow _)

end PathPairs

end Patterns.Weighted.AxisFlow
