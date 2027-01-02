import Patterns.AxisFlowCubicReciprocal

/-!
# The corrected third moment of the ordinary mark

Dividing by the gap changes the third coefficient.
It subtracts twice the drift of the gap times the
variance. The size estimate still carries the variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def cubicOrdinary (p : ℕ) (x z : ℝ) :=
  cubicTile p x-2*cubicDrift p x z*Density.variance p x

theorem cubic_ratio_factor (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hz : 0 < z) (hd : 0 < saddleLoss p x) (ht : 0 ≤ t) (hb : (p:ℝ)*|t| ≤ 2)
    (hv : phaseVar x ≤ (p:ℝ)^2) (h : PhysicalPair p x z t U V) :
    CubicFactor (cubicRatio p x z t U V) (-(cubicDrift p x z)) p t := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  have ha : 0 ≤ 1-Density.share p x z^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
  obtain ⟨hi,hy⟩ := h.cubic_inverse hp hx hu hz hb
  rw [cubicDrift]
  refine cubic_reciprocal ht (mul_nonneg ha hd.le) ?_
    (h.cubic_near hp hx hu hz hd ht hb) (h.cubic_linear hp hx hu hz hd hv) hi hy
  have hh := Density.mean_nonneg hp hx hu
  have hm : 0 ≤ Density.share p x z^2*saddleLoss p x := by positivity
  unfold saddleLoss Density.cost at hm ⊢
  linarith only [hm,hh]

theorem cubic_ordinary (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hz : 0 < z) (hd : 0 < saddleLoss p x) (ht : 0 ≤ t) (hb : (p:ℝ)*|t| ≤ 2)
    (hv : phaseVar x ≤ (p:ℝ)^2) (h : PhysicalPair p x z t U V) :
    ‖cubicError (cubicRatio p x z t U V*cubicMark p x t)
      (Density.variance p x) (cubicOrdinary p x z) t‖ ≤
      8*(p:ℝ)^2*t^3*Density.variance p x := by
  have hh : CubicControl (cubicMark p x t) (Density.variance p x) (cubicTile p x) p t :=
    ⟨cubic_second hp hx hu hd t,cubic_mark_bound hp hx hu hd ht⟩
  have hl := (cubic_ratio_factor hp hx hu hz hd ht hb hv h).product
    (by positivity) ht (Density.variance_nonneg hp hx hu) hh
  rw [cubicOrdinary,sub_eq_add_neg,← neg_mul,← mul_neg]
  exact hl

end Patterns.Weighted.AxisFlow
