import Patterns.AxisPressureChoose

/-!
# Bounds for the selected geometric parameters

The choice equation bounds x^p even after multiplication by p².
Only a fixed small bound on the truncated geometric correction
will be needed in the comparison with the odd reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density

variable {p : ℕ} {x z : ℝ}

def width (p : ℕ) (x : ℝ) := (1 + geom x) / p

theorem width_pos (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    0 < width p x := by
  have := geom_pos hx h
  unfold width
  positivity

theorem trial_width (hp : 55 ≤ p) (hx : x ≤ trial p) :
    40/3 ≤ (p:ℝ)*(1-x) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold trial at hx
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < 3*p)).mp
    (show (40:ℝ)/(3*p) ≤ 1-x by linarith)
  linarith

theorem width_le (hp : 55 ≤ p) (hx : x ≤ trial p) :
    width p x ≤ 3/40 := by
  have ht := sub_pos.mpr (hx.trans_lt (trial_range hp).2)
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold width geom
  field_simp
  linarith only [trial_width hp hx]

theorem geometric_cutoff (hp : 55 ≤ p) (hz : 2000*(p:ℝ)^2 ≤ z)
    (hx : 0 < x) (ht : x ≤ trial p) (he : test p z x = 0) :
    geom (x^p) ≤ 1/10000 := by
  have h := ht.trans_lt (trial_range hp).2
  have hw := pow_le_pow_left₀ (by norm_num) (trial_width hp ht) 2
  rw [mul_pow] at hw
  have hl : (2000:ℝ)*(40/3)^2 ≤ z*(1-x)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hz (sq_nonneg (1-x))
    linarith only [h₁,hw]
  have hg := mul_le_mul hl
    (show x^p ≤ x^(p-2) from pow_le_pow_of_le_one hx.le h.le (by omega))
    (pow_nonneg hx.le _) (le_trans (by norm_num) hl)
  have hy := pow_lt_one₀ hx.le h (show p ≠ 0 by omega)
  have hb : (1-x^p)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (pow_nonneg hx.le p) (sub_nonneg.mpr hy.le),
      pow_nonneg hx.le p]
  unfold test at he
  rw [geom,div_le_iff₀ (sub_pos.mpr hy)]
  linarith only [he,hb,hg]

end Patterns.Weighted.AxisPressure
