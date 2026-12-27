import Patterns.AxisFlowSaddleShift
import Patterns.AxisFlowSaddleShare
import Patterns.AxisFlowArcBounds

/-!
# Fixing all parameters of the circle readings

The offset removes the rate at the positive
root, including the orientation-dependent boundary.
The length displacement has opposite signs on
the two sides and uses the same positive magnitude.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density Set

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

structure SaddlePoint (c : Center) (z x : ℝ) : Prop where
  weight : 0 < z
  center : SaddleAt c z x
  loss : 0 < saddleLoss c.p x

def saddleScale (c : Center) := Real.sqrt (slotsAt c)

def saddleOffset (c : Center) (z x : ℝ) :=
  (rowShift c:ℝ)*saddleRate c.p z (saddleTilt c.p x) x +
    saddleTilt c.p x*((offset c:ℝ)-1-c.n+
      ((degreeShift c:ℝ)+1-rowShift c)*(1+Density.geom x)-
      boundary c/(Density.root c.p z x+boundary c)*(1+Density.mean c.p x))

theorem saddle_scale_pos (c : Center) : 0 < saddleScale c := Real.sqrt_pos.mpr (slots_pos c)

theorem saddle_scale_sq (c : Center) : saddleScale c ^ 2 = slotsAt c :=
  Real.sq_sqrt (slots_pos c).le

def SaddlePoint.panel (h : SaddlePoint c z x) (d : ArcSide) : ArcPanel where
  dir := d
  radius := x
  scale := Density.base c.p z x
  amplify := c.p*saddleScale c
  lengthMark := saddleTilt c.p x
  scoreMark := saddleRate c.p z (saddleTilt c.p x) x
  offsetMark := saddleOffset c z x
  adjust := d.orient*saddleScale c*slopeMove c.p x (Density.share c.p x z)/c.p
  radius_pos := h.center.1.1
  radius_lt := h.center.1.2
  scale_pos := Density.base_pos c.hp h.center.1.1 h.center.1.2 h.weight
  amplify_pos := mul_pos (Nat.cast_pos.mpr c.hp) (saddle_scale_pos c)

theorem SaddlePoint.move (h : SaddlePoint c z x) :
    0 < slopeMove c.p x (Density.share c.p x z) :=
  slope_move_pos c.hp h.center.1.1 h.center.1.2 h.weight h.loss

theorem SaddlePoint.signs (h : SaddlePoint c z x) :
    0 < (h.panel .before).adjust ∧ (h.panel .after).adjust < 0 := by
  have hp : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  have hl := saddle_scale_pos c
  have ht := h.move
  simp only [panel,ArcSide.orient,one_mul,neg_one_mul,neg_mul,neg_div,neg_lt_zero]
  exact ⟨by positivity,by positivity⟩

end Patterns.Weighted.AxisFlow
