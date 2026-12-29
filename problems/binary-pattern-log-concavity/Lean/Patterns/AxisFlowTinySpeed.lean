import Patterns.AxisFlowTinyWindow

/-!
# The speed and height at small radii

The loss at widths up to three contributes at most
one half to the speed. At larger widths the factor
from the share is already small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_speed (hp : 0 < p) (hw : p ≤ 54) (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 0 < z) (ht : z ≤ 1187800) : speed p z x ≤ 3 := by
  have hh : x < 1 := by linarith only [hu]
  by_cases hl : 4 ≤ p
  · have h₁ := pow_le_pow_of_le_one hx.le hh.le (show 1 ≤ p-3 by omega)
    rw [pow_one] at h₁
    have h₂ : (p:ℝ) ≤ 54 := by exact_mod_cast hw
    have h₃ := mul_le_mul (mul_le_mul ht h₂ (Nat.cast_nonneg p) (by norm_num))
      h₁ (pow_nonneg hx.le _) (by norm_num)
    exact (edge_speed (by omega : 3 ≤ p) hx (by linarith only [hu]) hz
      (by linarith only [h₃,hu])).trans (by linarith only [hu])
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh hz
  have hg := (angle_geo_range hx (by linarith only [hu])).2.2
  have hm := mul_le_of_le_one_left (Density.mean_nonneg hp hx hh) hf.le
  have hc : Density.cost p ≤ 1/2 := by
    have h₁ : (p:ℝ) ≤ 3 := by exact_mod_cast (show p ≤ 3 by omega)
    unfold Density.cost
    linarith only [h₁]
  rw [speed,Density.slope]
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hf.le),he,hg,hm,
    Density.mean_le_geom hp hx hh]

theorem CompactScan.tiny_height (h : CompactScan c z x) (hu : x ≤ 1/1000000000) :
    100 ≤ Density.profile c.p x z := by
  obtain ⟨hx,hh⟩ := h.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh h.data.weight
  have hv := (angle_spread_share hp h.small hx hu h.lower h.upper.le).2
  change 100 ≤ speed c.p z x^2/Density.spread c.p x (Density.share c.p x z)
  rw [le_div_iff₀ (Density.spread_pos hp hx hh he hf)]
  linarith only [hv,show 1 ≤ speed c.p z x^2 from one_le_pow₀ h.data.speed_lower]

end Patterns.Weighted.AxisFlow
