import Patterns.WeightedRows

/-!
# A uniform bound from the leading coefficient ratio

Separate the finite upper slope into four nonnegative factors.
Only the last factor can grow with the score. Keeping track of
the excess gives a bound uniform over both orientations and weights.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

def upperRate (k s l w e : ℝ) :=
  (k+1)*s*w*(s+w+1) /
    ((s+1)*(w+1)*(w+2)*(l+1+e*(s+w+1)/(w+1))^2)

theorem rate_factor (k s l w e : ℝ) :
    upperRate k s l w e =
      (k+1)/(l+1+e*(s+w+1)/(w+1))^2 * (s/(s+1)) *
        (w/((w+1)*(w+2))) * (s+w+1) := by
  rw [upperRate,div_mul_div_comm,div_mul_div_comm,div_mul_eq_mul_div]
  congr 1
  ring

theorem upper_rate {k s l w e m : ℝ}
    (hk : 1 ≤ k) (hs : 0 ≤ s) (hs' : s ≤ k+1)
    (hl : k ≤ 2*l+1) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hm : 0 ≤ m) (hm' : m ≤ 2*(w+1)) :
    upperRate k s l w e ≤ 4/(k+1) + 8/(m+4) := by
  have hk' : 0 < k := by linarith
  have hl' : 0 ≤ l := by linarith
  have h₁ : (k+1)/(l+1+e*(s+w+1)/(w+1))^2 ≤ 4/(k+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : k+1 ≤ 2*(l+1+e*(s+w+1)/(w+1)) := by
      linarith only [hl,show 0 ≤ e*(s+w+1)/(w+1) by positivity]
    linarith only [pow_le_pow_left₀ (by positivity) hu 2]
  have h₂ : s/(s+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₃ : w/((w+1)*(w+2)) ≤ 1/(w+3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h₄ : s+w+1 ≤ w+3+(k+1) := by linarith
  rw [rate_factor]
  calc
    _ ≤ 4/(k+1)*1*(1/(w+3))*(w+3+(k+1)) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        h₃ (by positivity) (by positivity)) h₄ (by positivity) (by positivity)
    _ = 4/(k+1)+4/(w+3) := by field_simp; ring
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

end Patterns.Weighted.DimerSign
