import Patterns.LocalGeometric

/-!
# Isolating the only loss in the bulk profile

Let S be the truncated sum. The diagonal variance terms cost less
than μ² − S². Only the mixed term e(1-e²)(p/2-1-m)² remains, and
its last factor is at most (p-2)²/4 for p ≥ 3.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density

variable {p : ℕ} {x e z : ℝ}

theorem slope_lower (hp : 0 < p) (hx : 0 < x) (h : x < 1) (he₀ : 0 < e) (he : e < 1) :
    1 + geom x + 1/2 + mean p x ≤ slope p x e := by
  have hm := mul_le_mul_of_nonneg_left (mean_midpoint hp hx h) (sub_pos.mpr he).le
  unfold slope cost
  linarith only [hm,he₀]

theorem diagonal (hp : 0 < p) (hx : 0 < x) (h : x < 1) (he₀ : 0 < e) (he : e < 1) :
    geom x * (1 + geom x) + e * variance p x +
      2 * (1 + geom x) * (1 + mean p x) + 1/4 ≤ slope p x e ^ 2 := by
  have hm := mean_nonneg hp hx h
  have hg := geom_pos hx h
  have hw := (mul_le_of_le_one_left (variance_nonneg hp hx h) he.le).trans
    (variance_le hp hx h)
  have hs := pow_le_pow_left₀ (by positivity) (slope_lower hp hx h he₀ he) 2
  linarith only [hw,hs]

theorem cost_square (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1) :
    (cost p - mean p x)^2 ≤ ((p:ℝ) - 2)^2 / 4 := by
  have hl : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hh : 0 < p := by omega
  have hm := mean_nonneg hh hx h
  have he := mean_midpoint hh hx h
  unfold cost
  nlinarith only [mul_nonneg hm (show 0 ≤ (p:ℝ)-2-mean p x by linarith)]

theorem share_loss (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    (1 - share p x z ^ 2) * words p x ^ 2 ≤ 4 * z * x^p := by
  have hw := words_pos hp hx h
  have ht : 0 < words p x ^ 2 + 4*z*x^p := by positivity
  unfold share
  rw [div_pow,Real.sq_sqrt ht.le]
  field_simp
  linarith only [sq_nonneg (4 * z * x^p)]

theorem mixed (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    share p x z * (1 - share p x z ^ 2) * (cost p - mean p x)^2 * words p x ^ 2 ≤
      ((p:ℝ)-2)^2 * z * x^p := by
  have hp' : 0 < p := by omega
  obtain ⟨he,he'⟩ := share_bounds hp' hx h hz
  have hh : 0 ≤ 1 - share p x z ^ 2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hh he'.le)
    (sq_nonneg (words p x))
  have hd := hb.trans (share_loss hp' hx h hz)
  have ht := mul_le_mul hd (cost_square hp hx h) (sq_nonneg _) (by positivity)
  linarith only [ht]

end Patterns.Weighted.LocalAxis
