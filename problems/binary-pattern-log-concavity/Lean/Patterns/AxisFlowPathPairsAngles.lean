import Patterns.AxisFlowPathPairsRoot

/-!
# How close the paired angles are to a right angle

The loss in the angle sum is at most half a spacing. It can occur only starting at six slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial PathSpectrum Real

variable {n m a b i j k d r : ℕ} {u v x y : ℝ} {P Q : ℝ[X]}

namespace PathPairs

theorem scale_pair (hu : i ≤ j) (hj : j ≤ n/2)
    (hs : n ≤ 2*(i+j)) (he : n ≤ 5 → n+1 ≤ 2*(i+j)) :
    cos (angle n (i+j)) ≤ 1/4 := by
  have hπ : angle n (i+j) ≤ π := by
    rw [angle,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (show ((i+j:ℕ):ℝ) ≤ (n:ℝ)+1 by exact_mod_cast (show i+j ≤ n+1 by omega)) pi_pos.le]
  rcases le_or_gt (n+1) (2*(i+j)) with ha|ha
  · have hb : π/2 ≤ angle n (i+j) := by
      rw [angle,div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (show (n:ℝ)+1 ≤ 2*((i+j:ℕ):ℝ)
        by exact_mod_cast ha) pi_pos.le]
    linarith only [cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hb,cos_pi_div_two]
  have hn : 6 ≤ n := by by_contra h; have := he (by omega); omega
  have h : (n:ℝ)=2*((i+j:ℕ):ℝ) := by exact_mod_cast (show n=2*(i+j) by omega)
  have hb : 0 ≤ π/2-angle n (i+j) := by
    rw [sub_nonneg,angle,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [congrArg (fun u => u*π) h,pi_pos]
  have ht : π/2-angle n (i+j) ≤ 1/4 := by
    rw [sub_le_comm,angle,le_div_iff₀ (by positivity)]
    linarith only [congrArg (fun u => u*π) h,pi_lt_d2,
      show (6:ℝ) ≤ n by exact_mod_cast hn]
  rw [← sin_pi_div_two_sub]
  exact (sin_le hb).trans ht

end PathPairs

end Patterns.Weighted.AxisFlow
