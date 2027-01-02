import Patterns.AxisPressureTarget

/-!
# Bounds with a movable trial radius

The correction q is small as soon as the product of the
rescaled weight and the squared radius parameter reaches
7800. This test does not depend on the cutoff score.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density

variable {p : ℕ} {c u z x : ℝ}

theorem radius_floor (hp : 55 ≤ p) (hx : x ≤ radius p c) :
    c ≤ (p:ℝ)*(1-x) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold radius at hx
  rw [mul_comm,← div_le_iff₀ hp']
  linarith

theorem radius_width (hp : 55 ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 54) (hx : x ≤ radius p c) :
    width p x ≤ 1/c := by
  have ht := sub_pos.mpr (hx.trans_lt (radius_mem hp hc hc').2)
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₀ : 0 < c := by linarith
  unfold width geom
  field_simp
  linarith only [radius_floor hp hx]

theorem radius_cutoff (hp : 55 ≤ p) (hc : 8 ≤ c) (hc' : c ≤ 54)
    (hu : 0 < u) (hl : 7800 ≤ u*c^2) (hz : u*(p:ℝ)^2 ≤ z)
    (hx : 0 < x) (ht : x ≤ radius p c) (he : test p z x = 0) :
    geom (x^p) ≤ 1/100000 := by
  have h := ht.trans_lt (radius_mem hp hc hc').2
  have hw := pow_le_pow_left₀ (by linarith) (radius_floor hp ht) 2
  rw [mul_pow] at hw
  have hb : 7800 ≤ z*(1-x)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hz (sq_nonneg (1-x))
    linarith only [h₁,hl,mul_le_mul_of_nonneg_left hw hu.le]
  have hg := mul_le_mul hb
    (show x^p ≤ x^(p-2) from pow_le_pow_of_le_one hx.le h.le (by omega))
    (pow_nonneg hx.le _) (le_trans (by norm_num) hb)
  have hy := pow_lt_one₀ hx.le h (show p ≠ 0 by omega)
  have hv : (1-x^p)^2 ≤ 1 := by
    linarith only [mul_nonneg (pow_nonneg hx.le p) (sub_nonneg.mpr hy.le),
      pow_nonneg hx.le p]
  unfold test at he
  rw [geom,div_le_iff₀ (sub_pos.mpr hy)]
  linarith only [he,hv,hg]

end Patterns.Weighted.AxisPressure
