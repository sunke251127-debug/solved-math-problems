import Patterns.AxisFlowFarPair

/-!
# Cancellation of the odd loss on the central interval

The negative of the odd loss in the signed level
cancels its positive contribution to the secondary
bound. The combined comparison value is 1.341.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem FarShort.main_error (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : u ≤ 10)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    let H := Density.profile c.p x z
    let d := farLevel P K z
    |(pulseBranch c z x (d+1/10^12) (u/waveSD c z x) A B).re-broadModel H d u| ≤
      5*((H+1)*broadRatio c z x 164^2*broadError u) :=
  far_affine h.level.1 h.level.2.1 (far_error_affine _ _ _ _ _ _ _ _ _)
    ((h.change_level le_rfl zero_le_one).estimate hu hl hq)
    ((h.change_level zero_le_one le_rfl).estimate hu hl hq)

theorem far_cancel (P K : ℕ) (z H u : ℝ) :
    broadModel H (farLevel P K z) u-(farLoad P K z+17/50)*bellModel u =
      broadModel H (1341/1000) u := by
  unfold broadModel farLevel
  ring

theorem FarShort.comparison (h : FarShort P K c z x b) (hu : 0 ≤ u) (hl : u ≤ 10) :
    let H := Density.profile c.p x z
    broadModel H (1341/1000) u-5*((H+1)*broadRatio c z x 164^2)*broadError u ≤
      pulseRead c z x (farLevel P K z+1/10^12) u := by
  have hh : u ≤ pulseEnd c z x := by linarith only [hl,h.data.full]
  obtain ⟨A,B,hq,_,he⟩ := h.split hu hh ((h.central_scale hu hl).trans (by norm_num))
  have hm := h.main_error hu hl hq
  have hs := (Complex.abs_re_le_norm _).trans (h.second_center hu hl hq)
  dsimp only at hm ⊢
  rw [he,← far_cancel P K z]
  linarith only [(abs_le.mp hm).1,(abs_le.mp hs).1]

end Patterns.Weighted.AxisFlow
