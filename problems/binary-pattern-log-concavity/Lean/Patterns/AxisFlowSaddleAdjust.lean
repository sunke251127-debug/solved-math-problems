import Patterns.AxisFlowSaddlePanel

/-!
# Exact correction on each side of a minimizing length

The product of the marking scales is proportional
to the number of slots. Their ratio is independent
of that number.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density Set

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

theorem SaddlePoint.adjust_product (h : SaddlePoint c z x) (d : ArcSide) :
    (h.panel d).adjust*(h.panel d).amplify =
      slotsAt c*(d.orient*slopeMove c.p x (Density.share c.p x z)) := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  simp only [panel]
  rw [← saddle_scale_sq c]
  field_simp <;> ring

theorem SaddlePoint.adjust_quotient (h : SaddlePoint c z x) (d : ArcSide) :
    (h.panel d).adjust/(h.panel d).amplify =
      d.orient*slopeMove c.p x (Density.share c.p x z)/(c.p:ℝ)^2 := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hs := saddle_scale_pos c
  simp only [panel]
  field_simp <;> ring

def SaddlePoint.leadingRate (h : SaddlePoint c z x) (d : ArcSide) (y : ℝ) :=
  slotsAt c*(saddleRate c.p z (h.panel d).lengthMark y-(h.panel d).scoreMark) +
    (h.panel d).adjust*(h.panel d).amplify*(d.translate x y-1)

theorem SaddlePoint.leadingRate_eq (h : SaddlePoint c z x) (d : ArcSide) :
    h.leadingRate d = fun y => slotsAt c*saddleJet d c.p z x y := by
  funext y
  rw [leadingRate,h.adjust_product]
  simp only [panel,saddleJet]
  ring

theorem SaddlePoint.cancel (h : SaddlePoint c z x) (d : ArcSide) :
    h.leadingRate d x = 0 ∧ HasDerivAt (h.leadingRate d) 0 x := by
  rw [h.leadingRate_eq]
  obtain ⟨he,hd⟩ := saddle_jet d (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight h.loss
  exact ⟨by simp only [he,mul_zero],by simpa only [mul_zero] using hd.const_mul (slotsAt c:ℝ)⟩

end Patterns.Weighted.AxisFlow
