import Patterns.AxisFlowMarkGeometric
import Patterns.AxisFlowMarkOrdinary

/-!
# The two contributions to the fixed-fraction variance

Both summands are nonnegative and controlled by the
geometric variance. Their sum is at most the full
spread, including the variance of the tile choice.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem SaddlePoint.mark_variances (h : SaddlePoint c z x) (hr : h.range) :
    0 ≤ markVar c.p x z ∧ markVar c.p x z ≤ phaseVar x ∧
    phaseVar x ≤ (c.p:ℝ)^2 ∧
    phaseVar x+markVar c.p x z ≤ Density.spread c.p x (Density.share c.p x z) := by
  obtain ⟨hx,hu⟩ := h.center.1
  obtain ⟨he,hf⟩ := Density.share_bounds (show 0 < c.p from c.hp) hx hu h.weight
  have hg := Density.geom_pos hx hu
  have hv := Density.variance_nonneg (show 0 < c.p from c.hp) hx hu
  have hm : 0 ≤ 1-Density.share c.p x z^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
  have hh := h.geom_bound hr
  rw [markVar,phaseVar,saddle_spread,fixedSpread]
  refine ⟨mul_nonneg he.le hv,?_,?_,le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg he.le hm) (sq_nonneg _))⟩
  · have hu' := fixed_spread_upper (show 0 < c.p from c.hp) hx hu h.weight
    unfold fixedSpread at hu'
    linarith only [hu']
  rw [sq]
  exact mul_le_mul (by linarith only [hh]) hh (by positivity) (by positivity)

theorem mark_speed (p : ℕ) (x z : ℝ) :
    saddleTilt p x*phaseVar x+saddleTilt p x*markVar p x z =
      -slopeMove p x (Density.share p x z) := by
  unfold saddleTilt phaseVar markVar slopeMove fixedSpread
  ring

end Patterns.Weighted.AxisFlow
