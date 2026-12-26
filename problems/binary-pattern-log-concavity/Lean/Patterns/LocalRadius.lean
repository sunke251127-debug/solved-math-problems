import Patterns.LocalProfile
import Mathlib.Topology.Order.Compact

/-!
# Keeping all low profile values away from the open endpoints

For 0 < z ≤ U both radius bounds depend only on p and U.
In particular no continuity claim at a singular radius is needed.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Patterns.Density Set

def radii (p : ℕ) (U : ℝ) :=
  Icc (1 / (1 + ((p:ℝ)-2)^2 * U)) (((p:ℝ)-2)^2 / (1 + ((p:ℝ)-2)^2))

variable {p : ℕ} {x z U : ℝ}

theorem radii_inside (hu : 0 < U) : radii p U ⊆ Ioo 0 1 := by
  rintro _ ⟨hl,hr⟩
  refine ⟨lt_of_lt_of_le (by positivity) hl,hr.trans_lt ?_⟩
  exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ one_pos)

theorem left_radius (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hu : z ≤ U) (hd : profile p x z ≤ 1) :
    1 / (1 + ((p:ℝ)-2)^2 * U) ≤ x := by
  have hs : 1 ≤ series p x := by
    have hh := series_mono (show 1 ≤ p by omega) hx h
    simpa [series,div_self (sub_pos.mpr h).ne'] using hh
  have hl : 1 < ((p:ℝ)-2)^2 * U * x := by
    have hh := (mul_le_mul_of_nonneg_left (one_le_pow₀ hs (n:=4)) (sq_nonneg x)).trans_lt
      (barrier hp hx h hz hd)
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg ((p:ℝ)-2)))
      (pow_le_pow_of_le_one hx.le h.le hp) (pow_pos hx p).le
      (mul_nonneg (sq_nonneg _) (hz.le.trans hu))
    apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
    linarith only [hh,hm]
  have := hz.trans_le hu
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl,hx]

theorem right_radius (hp : 3 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) : x ≤ ((p:ℝ)-2)^2 / (1 + ((p:ℝ)-2)^2) := by
  have hp' : 0 < p := by omega
  obtain ⟨he,he'⟩ := share_bounds hp' hx h hz
  have hh : share p x z * (1 - share p x z ^ 2) ≤ 1 := by
    exact (mul_le_of_le_one_right he.le (sub_le_self _ (sq_nonneg _))).trans he'.le
  have hi := (mul_le_of_le_one_left (sq_nonneg _) hh).trans (cost_square hp hx h)
  have hm := mean_nonneg hp' hx h
  have hg := geom_pos hx h
  have hl : geom x ≤ ((p:ℝ)-2)^2 := by
    linarith only [hg,hm,mul_nonneg hg.le hm,(loss_of_dip hp' hx h hz hd).trans_le hi]
  rw [le_div_iff₀ (by positivity)]
  rw [geom,div_le_iff₀ (sub_pos.mpr h)] at hl
  linarith only [hl]

theorem dip_radius (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) (hu : z ≤ U)
    (hd : profile p x z ≤ 1) : x ∈ radii p U := by
  have hp' : 13 < p := lt_of_not_ge fun h' => hd.not_gt (short_profile hp h' hx h hz)
  exact ⟨left_radius (by omega) hx h hz hu hd,right_radius (by omega) hx h hz hd⟩

end Patterns.Weighted.LocalAxis
