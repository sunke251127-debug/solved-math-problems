import Patterns.DimerSignRate

/-!
# The finite correction to the two limiting constants

Separate the loss of one power of the score from the
boundary correction. All assumptions are inequalities on
real parameters, so the estimate is independent of parity.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {k s b w e : ℝ}

def profile (w e : ℝ) :=
  4 / (1+2*e/(w+1))^2 * (w/((w+1)*(w+2)))

theorem profile_nonneg (hw : 0 ≤ w) (e : ℝ) : 0 ≤ profile w e := by
  unfold profile
  positivity

theorem profile_remainder (hw : 0 ≤ w) (he : 0 ≤ e) : profile w e * w ≤ 4 := by
  have ha : 1 ≤ (1+2*e/(w+1))^2 := one_le_pow₀ (by
    exact le_add_of_nonneg_right (by positivity))
  have hb : w/((w+1)*(w+2))*w ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  rw [profile,mul_assoc]
  exact (mul_le_mul (div_le_self (by norm_num : (0:ℝ) ≤ 4) ha) hb (by positivity)
    (by norm_num)).trans_eq (mul_one _)

theorem profile_den (hk : 1 ≤ k) (hs : k ≤ s) (hb : k ≤ 2*b+1)
    (hw : 0 ≤ w) (he : 0 ≤ e) :
    (k+1)/(b+1+e*(s+w+1)/(w+1))^2 ≤ (4/(1+2*e/(w+1))^2)/(k+1) := by
  have ha : (k+1)*(1+2*e/(w+1)) ≤ 2*(b+1+e*(s+w+1)/(w+1)) := by
    have hv : (k+1)*e/(w+1) ≤ e*(s+w+1)/(w+1) :=
      div_le_div_of_nonneg_right (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) he) (by positivity)
    have ha : (k+1)*(1+2*e/(w+1)) = k+1+2*((k+1)*e/(w+1)) := by ring
    rw [ha]
    linarith only [hb,hv]
  have hk' : 0 < k := by linarith
  have hs' := hk'.trans_le hs
  have hl : 0 ≤ b := by linarith
  rw [le_div_iff₀ (by positivity : 0 < k+1),div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) ha 2]

theorem profile_num (hs : 0 ≤ s) (hs' : s ≤ k+1) (hw : 0 ≤ w) :
    s/(s+1)*(s+w+1) ≤ k+1+w := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ s+1),hw]

theorem correction_le (hk : 1 ≤ k) (hs : k ≤ s) (hs' : s ≤ k+1)
    (hb : k ≤ 2*b+1) (hw : 0 ≤ w) (he : 0 ≤ e) :
    upperRate k s b w e ≤ profile w e + 4/(k+1) := by
  have ha := profile_den hk hs hb hw he
  have hk' : 0 < k := by linarith
  have hs₀ := hk'.le.trans hs
  have hu := profile_num hs₀ hs' hw
  rw [rate_factor]
  calc
    _ = (k+1)/(b+1+e*(s+w+1)/(w+1))^2 * (w/((w+1)*(w+2))) *
        (s/(s+1)*(s+w+1)) := by ring
    _ ≤ (4/(1+2*e/(w+1))^2)/(k+1) * (w/((w+1)*(w+2))) * (k+1+w) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) hu
        (by positivity) (by positivity)
    _ = profile w e + profile w e * w / (k+1) := by
      rw [profile]
      field_simp
    _ ≤ _ := add_le_add le_rfl
      (div_le_div_of_nonneg_right (profile_remainder hw he) (by positivity))

end Patterns.Weighted.DimerSign
