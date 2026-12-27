import Patterns.AxisPressureRates
import Patterns.AxisPressureFloors

/-!
# Bootstrap the drop bound twice

At low drop the normalized score must first exceed 8.
This improves the derivative-to-loss ratio, so the same
estimate now forces the normalized score past 9.7.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Real Switch Low AxisBand Density.Barrier

variable {K j : ℕ} {t b r : ℝ}

theorem response_upgrade (ht : 0 < t) (ho : j%2=1) (hb : 0 < b)
    (hu : b < ((j:ℝ)+1)/√t) (hr : r*(1+4*t) ≤ 2*b*t-1) :
    r * loss j t ≤ response (j/2) t := by
  have hs := Real.sqrt_pos.mpr ht
  have hl : 2*√t ≤ disc t := by
    unfold disc
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt ht.le]
    linarith
  rw [lt_div_iff₀ hs] at hu
  have hh := mul_le_mul hu.le hl (by positivity) (by positivity)
  have hg : (1+4*t)*r ≤ ((j:ℝ)+1) * disc t - 1 := by
    rw [show b*√t*(2*√t) = 2*b*t by
      rw [show b*√t*(2*√t) = 2*b*(√t)^2 by ring,Real.sq_sqrt ht.le]] at hh
    linarith only [hh,hr]
  have hw := mul_le_mul_of_nonneg_right hg
    (by unfold loss; positivity : 0 ≤ loss j t)
  rw [mul_assoc] at hw
  exact le_of_mul_le_mul_left (hw.trans (radial_bound ht ho)) (by positivity)

theorem terminal_response (ht : 756 ≤ t) (hj : 279 ≤ j) (ho : j%2=1)
    (hd : scale 1 j * ((j:ℝ)+1) * response (j/2) t ≤ 1/4) :
    121/25 * loss j t ≤ response (j/2) t := by
  have ht' : 0 < t := by linarith
  have hh : (280:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast (show 280 ≤ j+1 by omega)
  have hl := mul_le_mul (scale_floor (show 278 ≤ j by omega)) hh
    (by norm_num) (by unfold scale; positivity)
  have hi := (response_bounds ht' (j/2)).1
  rw [show 2*(j/2)+1 = j by omega,← one_mul (loss j t)] at hi
  have hu := score_improve ht' ho hd one_pos hi
    (b:=8) (by linarith only [hl,eight_limit])
  have hm := response_upgrade ht' ho (by norm_num) hu
    (r:=39/10) (by linarith only [ht])
  have hv := score_improve ht' ho hd (by norm_num) hm
    (b:=97/10) (by linarith only [hl,last_limit])
  exact response_upgrade ht' ho (by norm_num) hv (by linarith only [ht])

theorem at_fourth (hk : 278 ≤ K) (ht : 756 ≤ t)
    (hd : scale 1 (firstOddAtLeast K) * ((firstOddAtLeast K:ℝ)+1) *
      response (firstOddAtLeast K / 2) t ≤ 1/4) :
    944/1000 ≤ oddGap (firstOddAtLeast K) t := by
  have hh := terminal_response ht (first_ge hk) (firstOddAtLeast_odd K) hd
  have hs := scale_floor (hk.trans (le_firstOddAtLeast K))
  have hl := mul_le_mul_of_nonneg_left hh (by unfold scale; positivity :
    0 ≤ scale 1 (firstOddAtLeast K) * ((firstOddAtLeast K:ℝ)+1))
  unfold oddGap
  linarith only [hs,hl,hd]

end Patterns.Weighted.AxisPressure
