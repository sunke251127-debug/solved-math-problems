import Patterns.AxisFlowCompactSpeed

/-!
# A numerical gap above one at every candidate saddle

The estimate applies to the full interval of compact
weights. The denominator of the density profile stays
strictly positive at any positive radius below one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem profile_excess (he : 0 ≤ e) (hg : 0 ≤ g) (hv : 0 < v)
    (hm : m^2 ≤ 813*(1+g)) (hf : (1+e)*(1+g)/2048 ≤ m^2-v) :
    1+3/5000000 < m^2/v := by
  rw [lt_div_iff₀ hv]
  linarith only [hv,hm,hf,mul_nonneg he (show 0 ≤ 1+g by positivity)]

theorem SaddleAt.profile_excess (h : SaddleAt c z x) (hz : 0 < z)
    (hw : c.p ≤ 54) (hn : c.n < 163*c.k) (ht : z ≤ 1187800) :
    1+3/5000000 < Density.profile c.p x z := by
  obtain ⟨hx,hu⟩ := h.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu hz
  exact AxisFlow.profile_excess he.le (Density.geom_pos hx hu).le
    (Density.spread_pos (show 0 < c.p from c.hp) hx hu he hf) (h.speed_square hz hw hn)
    (compact_margin (show 0 < c.p from c.hp) hw hx hu hz ht)

theorem SaddleAt.radius_bound (h : SaddleAt c z x) (hz : 0 < z)
    (hn : c.n < 163*c.k) : x ≤ 163/164 := by
  have hh := h.geom_le hz hn
  rw [Density.geom,div_le_iff₀ (sub_pos.mpr h.1.2)] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
