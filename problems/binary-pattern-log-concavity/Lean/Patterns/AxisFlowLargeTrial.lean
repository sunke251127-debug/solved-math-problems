import Patterns.AxisPressureHigh

/-!
# An upper bound on the reference at high weight

A valid weight gives a density bound for every larger
weight. Here one fixed certificate suffices at all widths.
The density comparison can use a width larger than P.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint LongPattern LastShift CriticalOrder Filter Set

variable {P K J : ℕ} {c : Center} {a b d z : ℝ}

set_option maxRecDepth 4000 in
theorem large_trial : Certificate 270 (10^22) 54 (1/5) := by
  norm_num [Certificate,AxisPressure.radius,upperSquare,lowerVar]
  rw [show (268:ℕ)=67*4 by decide,pow_mul]
  norm_num

theorem large_value (hp : 1 ≤ P) (hv : b ∈ valid P K) (hz : b ≤ z) (ht : z ≤ 2*b)
    (hu : 10^28 ≤ z/(P:ℝ)^2) : reference P K z < 1/5 := by
  have hp' : 0 < P := hp
  rw [le_div_iff₀ (by positivity)] at hu
  have hw : max P 270 ≤ 270*P := max_le (by omega) (by omega)
  have hw' : ((max P 270:ℕ):ℝ) ≤ 270*P := by exact_mod_cast hw
  have hs := pow_le_pow_left₀ (by positivity) hw' 2
  have hl : 10^22*((max P 270:ℕ):ℝ)^2 ≤ b := by
    linarith only [hu,ht,hs,sq_nonneg (P:ℝ)]
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hl
  obtain ⟨_,hx,he⟩ := large_trial.profile_bound (le_max_right P 270) hl
  exact (Slope.antitone P K hb.le hz).trans_lt
    ((valid_profile hp hb hv (le_max_left P 270) hx).trans_lt he)

end Patterns.Weighted.AxisFlow
