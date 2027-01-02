import Patterns.AxisFlowEdgeHeight
import Patterns.AxisFlowWaveSpread

/-!
# The variance scale at a supported saddle

The unrestricted geometric contribution to the spread
already dominates the radius. Thus a lower bound for
the product of slot count and radius is also a lower
bound for the total spread.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem spread_radius (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    x ≤ Density.spread p x (Density.share p x z) := by
  have hg := Density.geom_pos hx hu
  have h₁ : x ≤ Density.geom x := by
    rw [Density.geom,le_div_iff₀ (sub_pos.mpr hu)]
    linarith only [sq_nonneg x]
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  have ht := Density.variance_nonneg hp hx hu
  have hb : 0 ≤ 1-Density.share p x z^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
  rw [saddle_spread,fixedSpread]
  apply le_trans (h₁.trans (le_mul_of_one_le_right hg.le (le_add_of_nonneg_right hg.le)))
  exact (le_add_of_nonneg_right (mul_nonneg he.le ht)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg he.le hb) (sq_nonneg _)))

theorem SaddleAt.total_spread (h : SaddleAt c z x) (hz : 0 < z) :
    waveSD c z x^2 = (slotsAt c:ℝ)*Density.spread c.p x (Density.share c.p x z) := by
  have hv := h.1.1.le.trans (spread_radius (show 1 ≤ c.p from c.hp) h.1.1 h.1.2 hz)
  rw [waveSD,mul_pow,saddle_scale_sq,Real.sq_sqrt hv]

theorem SaddleAt.radius_spread (h : SaddleAt c z x) (hz : 0 < z) :
    (slotsAt c:ℝ)*x ≤ waveSD c z x^2 := by
  rw [h.total_spread hz]
  exact mul_le_mul_of_nonneg_left (spread_radius (show 1 ≤ c.p from c.hp) h.1.1 h.1.2 hz) (slots_pos c).le

def spaced (c : Center) (z x : ℝ) (d : ℕ) (b : ℝ) : Prop :=
  2*c.k+d < c.n ∧ b < (slotsAt c:ℝ)*x ∧ b < waveSD c z x^2

end Patterns.Weighted.AxisFlow
