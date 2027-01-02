import Patterns.AxisPressureSeventh

/-!
# A bound on loss from a bound on the derivative

After division by the discriminant, the coefficient of the
odd loss is greater than 10/3. In particular a logarithmic
drop at most one quarter costs at most 3/40 in value.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Real Switch AxisBand Density.Barrier

variable {P j : ℕ} {z t : ℝ}

theorem disc_scale (ht : 2000 ≤ t) (h : 7 < ((j:ℝ)+1)/√t) :
    10/3*(1+4*t) ≤ ((j:ℝ)+1) * disc t - 1 := by
  have ht' : 0 < t := by linarith
  have hs := Real.sqrt_pos.mpr ht'
  have hl : 2*√t ≤ disc t := by
    unfold disc
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt ht'.le]
    linarith
  rw [lt_div_iff₀ hs] at h
  have hh := mul_le_mul h.le hl (by positivity) (by positivity)
  nlinarith only [hh,ht,Real.sq_sqrt ht'.le]

theorem radial_response (ht : 2000 ≤ t) (ho : j%2=1)
    (h : 7 < ((j:ℝ)+1)/√t) : 10/3 * loss j t ≤ response (j/2) t := by
  have ht' : 0 < t := by linarith
  have hh := mul_le_mul_of_nonneg_right (disc_scale ht h)
    (by unfold loss; positivity : 0 ≤ loss j t)
  rw [mul_comm (10/3:ℝ),mul_assoc] at hh
  exact le_of_mul_le_mul_left (hh.trans (radial_bound ht' ho)) (by positivity)

theorem small_cost (hp : 1 ≤ P) (hz : 2000 ≤ z/(P:ℝ)^2)
    (ho : j%2=1) (hd : drop P j z ≤ 1/4) :
    scale 1 j - oddBranch P j z ≤ 3/40 := by
  have h := radial_response hz ho (large_score hp hz ho hd)
  have hh := mul_le_mul_of_nonneg_left h
    (by unfold scale; positivity : 0 ≤ scale 1 j * ((j:ℝ)+1))
  unfold drop at hd
  unfold oddBranch Low.oddGap
  linarith only [hd,hh]

end Patterns.Weighted.AxisPressure
