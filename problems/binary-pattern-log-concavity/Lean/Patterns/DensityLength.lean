import Patterns.DensityGate

/-! Classification of the strict bulk profile inequality at all positive
activities. The asymptotic identification with a moving column is separate. -/

noncomputable section
namespace Patterns.Density

variable {p : ℕ} {x z : ℝ}

theorem short_profile (hp : 0 < p) (hp' : p ≤ 13)
    (hx : 0 < x) (h : x < 1) (hz : 0 < z) : 1 < profile p x z := by
  have ⟨he,he'⟩ := share_bounds hp hx h hz
  exact (one_lt_div (spread_pos hp hx h he he')).mpr (short_gate hp hp' hx h he he')

theorem long_profile (hp : 14 ≤ p) (hx : 0 < x) (h : x ≤ 1/101) :
    profile p x (witness p x) < 1 := by
  have hp' : 0 < p := by omega
  have hx' : x < 1 := by linarith
  have hc : 6 ≤ cost p := by
    unfold cost
    have : (14:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have ht : geom x ≤ 1/100 := by
    unfold geom
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    linarith
  have hm := mean_le_geom hp' hx hx'
  have hw := variance_nonneg hp' hx hx'
  have hd := geom_pos hx hx'
  have hu : 0 < slope p x (5/6) := by
    unfold slope
    linarith [mean_nonneg hp' hx hx']
  have hb : slope p x (5/6) ≤ (151/300)*cost p := by
    unfold slope
    linarith
  unfold profile
  rw [witness_share hp' hx hx', div_lt_one (spread_pos hp' hx hx' (by norm_num) (by norm_num))]
  have hz := pow_le_pow_left₀ hu.le hb 2
  have hv : 36 ≤ cost p ^ 2 := by nlinarith
  have hl : (599:ℝ)/600 * cost p ≤ cost p - mean p x := by linarith
  have hr := pow_le_pow_left₀ (by linarith) hl 2
  unfold spread
  linarith only [hz, hv, hr, hw, mul_pos hd (by linarith : 0 < 1+geom x)]

/-- The extra pattern has length p+2, so the first length admitting a dip is 16. -/
theorem profile_iff (hp : 0 < p) :
    (∀ x z : ℝ, 0 < x → x < 1 → 0 < z → 1 < profile p x z) ↔ p + 2 ≤ 15 := by
  constructor
  · intro h
    by_contra hn
    have hx : (0:ℝ) < 1/101 := by norm_num
    exact (long_profile (by omega : 14 ≤ p) hx le_rfl).not_ge
      (h _ _ hx (by norm_num) (witness_pos hp hx (by norm_num))).le
  · intro h x z hx hx' hz
    exact short_profile hp (by omega) hx hx' hz

end Patterns.Density
