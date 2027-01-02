import Patterns.AxisFlowSaddleRate

/-!
# The monomer fraction on the tilted ray

The same tilt gives zero logarithmic directional
derivative of the monomer fraction. The remaining
variation of speed is precisely the fixed-fraction term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem share_weight (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (fun w => Density.share p x w)
      (-(Density.share p x z)*(1-Density.share p x z ^ 2)/(2*z)) z := by
  have hg : 0 < Density.gap p z x := Density.gap_pos hx hz
  have h := (hasDerivAt_const z (Density.words p x)).div (gap_weight p hx hz) hg.ne'
  convert h using 1
  rw [show Density.share p x z = Density.words p x/Density.gap p z x from rfl]
  field_simp
  linarith only [congrArg (fun u => Density.words p x*u) (saddle_identity p hx hz)]

theorem saddle_share (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hd : 0 < saddleLoss p x) :
    Density.euler (fun w => Density.share p x w) z+
      saddleTilt p x*Density.euler (fun y => Density.share p y z) x = 0 := by
  unfold Density.euler
  rw [(share_weight p hx hz).deriv,(Density.share_deriv hp hx hu hz).deriv,
    show Density.mean p x-Density.cost p = -saddleLoss p x by unfold saddleLoss; ring]
  unfold saddleTilt
  field_simp <;> ring

theorem speed_weight (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    Density.euler (fun w => AxisPressure.speed p w x) z =
      Density.share p x z*(1-Density.share p x z^2)*saddleLoss p x/2 := by
  have hh := (hasDerivAt_const z ((p:ℝ)/2+1+Density.geom x)).sub
    ((share_weight p hx hz).mul_const (saddleLoss p x))
  have he : (fun w => AxisPressure.speed p w x) =
      fun w => (p:ℝ)/2+1+Density.geom x-Density.share p x w*saddleLoss p x :=
    funext fun _ => saddle_speed _ _ _
  have ht : HasDerivAt (fun w => (p:ℝ)/2+1+Density.geom x-Density.share p x w*saddleLoss p x)
      (0-(-(Density.share p x z)*(1-Density.share p x z ^ 2)/(2*z))*saddleLoss p x) z := hh
  rw [he,Density.euler,ht.deriv]
  field_simp <;> ring

theorem saddle_speed_move (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (hd : 0 < saddleLoss p x) :
    Density.euler (fun w => AxisPressure.speed p w x) z+
      saddleTilt p x*Density.euler (AxisPressure.speed p z) x =
        -slopeMove p x (Density.share p x z) := by
  rw [speed_weight p hx hz]
  unfold Density.euler AxisPressure.speed
  rw [(Density.slope_deriv hp hx hu hz).deriv,saddle_spread]
  unfold saddleTilt slopeMove
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
