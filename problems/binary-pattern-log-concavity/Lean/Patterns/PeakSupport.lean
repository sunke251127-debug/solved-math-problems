import Patterns.PeakLog

/-! Reassemble the three logarithmic inequalities. The scale and
the trial activity are rational whenever the trial point is. -/

noncomputable section
namespace Patterns.Density.Peak
open Real Barrier

variable {p : ℕ} {x r y a A B z : ℝ}

theorem price_pos (hp : 0 < p) (hr : 0 < r) (hB : 0 < B) (hA : B < A) :
    0 < price p A B r := by
  have hi := hB.trans hA
  have ht := sub_pos.mpr hA
  unfold price factor
  positivity

private lemma log_price (hp : 0 < p) (hr : 0 < r) (hB : 0 < B) (hA : B < A) :
    log (price p A B r) =
      log ((p:ℝ)^2) + log (factor A B) + ((p:ℝ)-2)*(-log r) := by
  have hf : 0 < factor A B := by
    have hi := hB.trans hA
    have ht := sub_pos.mpr hA
    unfold factor
    positivity
  rw [price,← power_eq p hr,log_mul (by positivity) (by positivity),
    log_mul (by positivity) hf.ne', log_exp]

def support (N A B y a q : ℝ) :=
  angle A B y a + lift N A (y-A) - 2.00001*q

theorem support_le (hp : 37 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hr : 0 < r) (hr' : r < 1) (hB : 0 < B) (hA : B < A)
    (hA' : A = radius p r) (hy : y = radius p x)
    (ha : a = tilt y (share p x z)) (hq : x^p ≤ 0.000003) :
    support p A B y a (x^p) ≤ log z - log (price p A B r) := by
  have hp' : 0 < p := by omega
  have hi : 0 < y := by rw [hy,radius]; exact mul_pos (by positivity) (sub_pos.mpr h)
  have hf : 0 < a ∧ a < y := by
    rw [ha]
    exact tilt_range hi (share_bounds hp' hx h hz).1 (share_bounds hp' hx h hz).2
  have ht := sub_pos.mpr (pow_lt_one₀ hx.le h hp'.ne')
  rw [identity hp' hx h hz hy ha,
    log_mul (price_pos hp' hx hf.1 hf.2).ne' (by positivity),
    log_price hp' hx hf.1 hf.2,log_price hp' hr hB hA]
  unfold support
  linarith only [shifted hp hx h hr hr' hy hA',angle_le hf.1 hf.2 hB hA,
    omitted_le (pow_pos hx _).le hq]

theorem lower {v z₀ c : ℝ} (hz : 0 < z) (hu : 0 < z₀)
    (hv : v ≤ log z - log z₀) (hc : c < z₀*(1+v)) : c < z := by
  have ht : 1+v ≤ z/z₀ := by
    rw [← exp_log hz,← exp_log hu,← exp_sub]
    exact (show 1+v ≤ exp v by linarith only [add_one_le_exp v]).trans (exp_le_exp.mpr hv)
  exact hc.trans_le (by linarith only [(le_div_iff₀ hu).mp ht])

end Patterns.Density.Peak
