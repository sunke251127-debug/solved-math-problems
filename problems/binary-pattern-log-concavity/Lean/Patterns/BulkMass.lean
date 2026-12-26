import Patterns.BulkWeight
import Patterns.BulkOmission
import Patterns.BulkCharge

/-! A lower bound on the activity expressed directly in the scaled
variables. The error of the truncation is less than 1/450 in the exponent. -/

noncomputable section
namespace Patterns.Density.Barrier
open Real

variable {p : ℕ} {x z : ℝ}

theorem mass (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    (p:ℝ)^2 * factor (scale p x) (tilt (scale p x) (share p x z)) *
      exp (((p:ℝ)-2)*(-log x)) ≤ z := by
  have hm : 0 < 1 + mean p x := by linarith [mean_nonneg hp hx h]
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  have h1 : 0 ≤ 1-share p x z^2 := by nlinarith
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (truncation hp hx h) 2) h1
  rw [activity hp hx h hz] at ht
  rw [power_eq p hx, factor_eq (zero_lt_one.trans_le (scale_ge hp hx h)) he he', scale]
  field_simp
  linarith only [ht]

def penalty (s : ℝ) := 44.5*s + 640*s^2 + 6700*s^3

theorem penalty_le (hp : 14 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) :
    scale p x - 1/450 + penalty (1/p) ≤ ((p:ℝ)-2)*(-log x) := by
  have hp' : 0 < p := by omega
  have hp'' : (14:ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨hc,hr⟩ := close hp' hx h hz hd
  have hs : 0 < 1/(p:ℝ) := by positivity
  have he : radius p x * (1/p) = 1-x := by unfold radius; field_simp
  have hh := charge_le (Y := radius p x) (by linarith) hs (by rw [he]; linarith)
  rw [he, one_div_one_div] at hh
  have hi := charge_lower hr hs
  unfold penalty
  linarith only [hc,hh,hi,mul_le_mul_of_nonneg_left (log_lower hx h)
    (show 0 ≤ (p:ℝ)-2 by linarith)]

end Patterns.Density.Barrier
