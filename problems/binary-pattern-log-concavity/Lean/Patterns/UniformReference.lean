import Patterns.UniformOdd
import Patterns.AxisWords

/-!
# How much the reference falls below the scale of the actual score

The first retained odd score j can exceed the actual score k by one.
In that case j is at least three and the activity threshold is at least
two. The change of scale then consumes at most one sixth of the loss.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Axis Low

variable {t z : ℝ} {j k K P : ℕ}

theorem odd_drop (ht : 0 < t) (ho : j%2 = 1) (h : (start j:ℝ) ≤ t) :
    oddGap j t ≤ scale 1 j - t/((j:ℝ)+2) := by
  have hs : 0 ≤ scale 1 j := by unfold scale; positivity
  have hh := mul_le_mul_of_nonneg_left (odd_loss ht ho h)
    (by positivity : 0 ≤ (j:ℝ)+1)
  unfold oddGap
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) hs).trans_eq ?_
  unfold scale
  rw [show (j:ℝ)+1+1 = j+2 by ring]
  field_simp
  ring

theorem change_scale (ht : 0 < t) (ho : j%2 = 1) (h : (start j:ℝ) ≤ t)
    (hk : 1 ≤ k) (hj : j ≤ k+1) :
    scale 1 j ≤ scale 1 k + t/(6*((j:ℝ)+2)) := by
  have hd : 2*((j:ℝ)-k) ≤ t := by
    rcases le_or_gt j k with hl|hl
    · have hi : (j:ℝ) ≤ k := by exact_mod_cast hl
      linarith only [hi,ht]
    have he : 2 ≤ start j := by
      unfold start
      exact Nat.mul_le_mul (by omega : 1 ≤ j/2) (by omega : 2 ≤ j/2+1)
    have he' : (2:ℝ) ≤ start j := by exact_mod_cast he
    have hj' : (j:ℝ) ≤ k+1 := by exact_mod_cast hj
    linarith only [he',h,hj']
  have hl : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold scale
  rw [show (j:ℝ)+1+1 = j+2 by ring,show (k:ℝ)+1+1 = k+2 by ring]
  field_simp
  linarith only [hd,mul_le_mul_of_nonneg_left hl ht.le]

theorem start_eq (K : ℕ) : start (firstOddAtLeast K) = start K := by
  have hh : firstOddAtLeast K / 2 = K / 2 := by
    unfold firstOddAtLeast
    split <;> omega
  unfold start
  rw [hh]

theorem drop (hk : 1 ≤ K) (hi : K ≤ k) (ht : 0 < z/(P:ℝ)^2)
    (h : (start K:ℝ) ≤ z/(P:ℝ)^2) :
    reference P K z ≤ scale 1 k - 5*(z/(P:ℝ)^2)/(6*((firstOddAtLeast K:ℝ)+2)) := by
  rw [← start_eq K] at h
  have he := odd_drop ht (firstOddAtLeast_odd K) h
  have hs := change_scale ht (firstOddAtLeast_odd K) h (hk.trans hi)
    ((odd_le_succ K).trans (Nat.succ_le_succ hi))
  refine (min_le_right _ _).trans (he.trans ?_)
  refine (sub_le_sub hs (le_refl _)).trans_eq ?_
  field_simp
  ring

end Patterns.Weighted.Uniform
