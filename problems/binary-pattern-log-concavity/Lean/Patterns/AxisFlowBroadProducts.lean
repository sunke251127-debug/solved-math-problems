import Patterns.AxisFlowBroadCentered

/-!
# Two centered factors with a common phase scale

After removing the quadratic terms the extra real
error is a product of the two displacements.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem BroadCentered.product (ha : BroadCentered X d x) (hb : BroadCentered Y d y)
    (hd : 0 ≤ d) (hl : d ≤ 1) :
    ‖X*Y-1+↑((x+y)/2:ℝ)‖ ≤ 5/4*d*(x+y) := by
  have hs : ‖Y-1‖ ≤ d/2 := by
    linarith only [hb.diff,hb.small,mul_le_mul_of_nonneg_right hl hd]
  exact bell_product ha.nonneg hb.nonneg hd ha.cubic hb.cubic hb.norm hs

theorem BroadCentered.product_real (ha : BroadCentered X d x) (hb : BroadCentered Y d y) :
    |(X*Y-1+↑((x+y)/2:ℝ)).re| ≤ 9/4*d^2*(x+y) := by
  have hd := mul_le_mul ha.diff hb.diff (norm_nonneg _) ((norm_nonneg _).trans ha.diff)
  have he : X*Y-1+↑((x+y)/2:ℝ) =
      (X-1+↑(x/2:ℝ))+(Y-1+↑(y/2:ℝ))+(X-1)*(Y-1) := by
    push_cast
    ring
  rw [he,Complex.add_re,Complex.add_re]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (Complex.abs_re_le_norm _)).trans
  rw [norm_mul]
  linarith only [ha.real,hb.real,hd,mul_le_mul_of_nonneg_right ha.small hb.nonneg,
    mul_nonneg (sq_nonneg d) ha.nonneg]

theorem BroadCentered.turn (ha : BroadCentered X d x) (hb : BroadCentered Y d y)
    (hu : |u| ≤ d) (hl : d ≤ 1) :
    ‖bellRem (X*Y*phaseUnit u) u (x+y+u^2)‖ ≤ 2*d*(x+y+u^2) :=
  bell_turn (add_nonneg ha.nonneg hb.nonneg) hu (ha.product hb ((abs_nonneg _).trans hu) hl)

theorem BroadCentered.turn_real (ha : BroadCentered X d x) (hb : BroadCentered Y d y)
    (hu : |u| ≤ d) (hl : d ≤ 1) :
    |(bellRem (X*Y*phaseUnit u) u (x+y+u^2)).re| ≤ 4*d^2*(x+y+u^2) := by
  have he : bellRem (X*Y*phaseUnit u) u (x+y+u^2) =
      (X*Y-1+↑((x+y)/2:ℝ))+bellRem (phaseUnit u) u (u^2)+(X*Y-1)*(phaseUnit u-1) := by
    unfold bellRem
    push_cast
    ring
  have hv := add_nonneg ha.nonneg hb.nonneg
  have hd := (abs_nonneg u).trans hu
  have ht : |(phaseUnit u-1).re| ≤ d^2/2 := by
    have hm := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at hm
    linarith only [hm,broad_unit_quad u]
  have hn := broad_cross hv (ha.product hb hd hl) ((phase_unit_le u).trans hu) ht
  rw [he,Complex.add_re,Complex.add_re]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  linarith only [ha.product_real hb,broad_unit_real hu,hn,
    mul_nonneg (sq_nonneg d) hv,mul_nonneg (sq_nonneg d) (sq_nonneg u)]

end Patterns.Weighted.AxisFlow
