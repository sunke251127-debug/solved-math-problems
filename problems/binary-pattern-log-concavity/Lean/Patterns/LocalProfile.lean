import Patterns.LocalSpread

/-!
# An explicit lower bound on the weight of any density dip

A split r+s=p gives (rs)² < (p−2)² z whenever the profile is at
most one. In particular the extra pattern has length p+2 < 4√z.
No coefficient asymptotic or numerical input is used here.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density

variable {p r s : ℕ} {x z : ℝ}

theorem loss_of_dip (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) :
    2 * (1 + geom x) * (1 + mean p x) <
      share p x z * (1 - share p x z ^ 2) * (cost p - mean p x)^2 := by
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  have ht := (div_le_one (spread_pos hp hx h he he')).mp hd
  unfold spread at ht
  linarith only [ht,diagonal hp hx h he he']

theorem barrier (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) :
    x^2 * series p x ^ 4 < ((p:ℝ)-2)^2 * z * x^p := by
  have hp' : 0 < p := by omega
  have hl := (series_bound hp' hx h).trans_lt (loss_of_dip hp' hx h hz hd)
  have hh := (mul_lt_mul_of_pos_right hl (pow_pos (words_pos hp' hx h) 2)).trans_le
    (mixed hp hx h hz)
  have he : words p x = x * series p x := by rw [words,series,mul_div_assoc]
  rw [he] at hh
  linarith only [hh]

theorem split_bound (hp : 0 < p) (hrs : r+s = p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) : ((r:ℝ) * s)^2 < ((p:ℝ)-2)^2 * z := by
  have hp' : 13 < p := lt_of_not_ge fun h' => hd.not_gt (short_profile hp h' hx h hz)
  exact lt_of_mul_lt_mul_right
    ((series_fourth hrs hx h).trans_lt (barrier (by omega) hx h hz hd)) (pow_pos hx p).le

theorem weight_bound (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) : ((p:ℝ) + 2)^2 < 16 * z := by
  have hp' : 13 < p := lt_of_not_ge fun h' => hd.not_gt (short_profile hp h' hx h hz)
  have hp'' : (13:ℝ) < p := by exact_mod_cast hp'
  let r := p/2
  let s := (p+1)/2
  have hs : r+s = p := by unfold r s; omega
  have hs' : (r:ℝ) + s = p := by exact_mod_cast hs
  have h₁ : (s:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast (show s ≤ r+1 by unfold r s; omega)
  have h₂ : (r:ℝ) ≤ s := by exact_mod_cast (show r ≤ s by unfold r s; omega)
  have hi : ((p:ℝ)+2)*(p-2:ℝ) ≤ 4*r*s := by
    rw [← hs']
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hl := pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) hi 2
  have hh := split_bound hp hs hx h hz hd
  apply lt_of_mul_lt_mul_right _ (sq_nonneg ((p:ℝ) - 2))
  linarith only [hl,hh]

theorem large_profile (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hw : 16 * z ≤ ((p:ℝ) + 2)^2) : 1 < profile p x z :=
  lt_of_not_ge fun hd => hw.not_gt (weight_bound hp hx h hz hd)

end Patterns.Weighted.LocalAxis
