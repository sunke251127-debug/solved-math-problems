import Patterns.AxisPressureWindow
import Patterns.Cutoff
import Patterns.LowRoot

/-!
# Lower bounds on the first retained odd gap

Three evaluations at integer-root weights suffice for the
bounded part of the comparison. They retain the loss from
the first odd column even at even score cutoffs.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Switch Low

variable {j K : ℕ} {t a r : ℝ}

theorem first_ge (hk : 278 ≤ K) : 279 ≤ firstOddAtLeast K := by
  have := le_firstOddAtLeast K
  have := firstOddAtLeast_odd K
  omega

theorem scale_floor (hj : 278 ≤ j) : 996/1000 ≤ scale 1 j := by
  have hh : (278:ℝ) ≤ j := by exact_mod_cast hj
  unfold scale
  field_simp
  linarith

theorem odd_floor (ha : 22 ≤ a) (ha' : a ≤ 27) (hk : 278 ≤ K)
    (ht : 0 ≤ t) (hu : t ≤ a*(a+1)) (hr : 41/10 * 280 * ratioRoot a ^ 280 ≤ 996/1000-r) :
    r ≤ oddGap (firstOddAtLeast K) t := by
  have hj := first_ge hk
  have he := (at_most ha ha' hj (firstOddAtLeast_odd K) ht hu).trans hr
  have hs := scale_floor (show 278 ≤ firstOddAtLeast K by omega)
  have hh : scale 1 (firstOddAtLeast K) ≤ 1 := by
    unfold scale
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hl : 0 ≤ ((firstOddAtLeast K:ℝ)+1)*loss (firstOddAtLeast K) t := by
    unfold loss
    positivity
  unfold oddGap
  linarith only [hs,he,mul_le_of_le_one_left hl hh]

theorem at_first (hk : 278 ≤ K) (ht : 0 ≤ t) (hu : t ≤ 600) :
    98/100 ≤ oddGap (firstOddAtLeast K) t := by
  apply odd_floor (a:=24) (by norm_num) (by norm_num) hk ht (by linarith)
  rw [show (280:ℕ) = 70*4 by decide,pow_mul]
  norm_num [ratioRoot]

theorem at_second (hk : 278 ≤ K) (ht : 0 ≤ t) (hu : t ≤ 702) :
    964/1000 ≤ oddGap (firstOddAtLeast K) t := by
  apply odd_floor (a:=26) (by norm_num) (by norm_num) hk ht (by linarith)
  rw [show (280:ℕ) = 70*4 by decide,pow_mul]
  norm_num [ratioRoot]

theorem at_third (hk : 278 ≤ K) (ht : 0 ≤ t) (hu : t ≤ 756) :
    952/1000 ≤ oddGap (firstOddAtLeast K) t := by
  apply odd_floor (a:=27) (by norm_num) (by norm_num) hk ht (by linarith)
  rw [show (280:ℕ) = 70*4 by decide,pow_mul]
  norm_num [ratioRoot]

end Patterns.Weighted.AxisPressure
