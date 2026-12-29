import Patterns.AxisFlowPackMargin
import Patterns.AxisFlowPackAll

/-!
# A strict density margin throughout the compact region

For every width from one to 54 the squared slope exceeds
the spread by an explicit positive amount. This theorem
has no restriction on the cutoff and no lower bound on
the radius apart from strict positivity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p : ℕ} {x z : ℝ}

theorem compact_margin (hp : 1 ≤ p) (hw : p ≤ 54) (hx : 0 < x) (hu : x < 1)
    (hz : 0 < z) (ht : z ≤ 1187800) :
    (1+Density.share p x z)*(1+Density.geom x)/2048 ≤
    Density.slope p x (Density.share p x z)^2 - Density.spread p x (Density.share p x z) := by
  by_cases h : p = 1
  · subst p
    exact Packed.width_one hx hu (Density.share_bounds hp hx hu hz).1.le
  have hh : 2 ≤ p := by omega
  exact Packed.margin hh hx hu hz ht (Packed.covered hh hw (Density.geom_pos hx hu).le)

theorem compact_profile (hp : 1 ≤ p) (hw : p ≤ 54) (hx : 0 < x) (hu : x < 1)
    (hz : 0 < z) (ht : z ≤ 1187800) :
    1 < Density.profile p x z := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  have hg := Density.geom_pos hx hu
  have hm := compact_margin hp hw hx hu hz ht
  rw [Density.profile,lt_div_iff₀ (Density.spread_pos hp hx hu he hf),one_mul]
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) hm)

end Patterns.Weighted.AxisFlow
