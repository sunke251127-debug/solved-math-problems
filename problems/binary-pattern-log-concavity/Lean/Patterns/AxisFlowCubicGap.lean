import Patterns.AxisFlowCubicGeometric

/-!
# Squaring the centered difference of the two roots

The square eliminates the choice of square root. Its
two summands have weights equal to the square of the
ordinary share and its complement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def cubicGap (p : ℕ) (x z t : ℝ) (U V : ℂ) :=
  (U-V)/(Density.gap p z x:ℂ)*phaseUnit (-(1+Density.mean p x)*t)

def cubicRatio (p : ℕ) (x z t : ℝ) (U V : ℂ) :=
  (Density.gap p z x:ℂ)/(U-V)*phaseUnit ((1+Density.mean p x)*t)

def cubicDrift (p : ℕ) (x z : ℝ) :=
  (1-Density.share p x z^2)*saddleLoss p x

theorem PhysicalPair.discriminant (h : PhysicalPair p x z t U V)
    (hx : 0 < x) (hz : 0 < z) :
    (U-V)^2 = arcStep p (arcPoint x t)^2+
      ((Density.gap p z x:ℂ)^2-(Density.words p x:ℂ)^2)*phaseUnit (p*t) := by
  have he := congrArg Complex.ofReal (saddle_identity p hx hz)
  push_cast at he
  have hb := h.prod
  rw [phase_arc_power,Complex.ofReal_pow] at hb
  rw [h.lin,he]
  linear_combination -4 * hb

theorem cubic_gap_square (hd : D ≠ 0) (hs : B ≠ 0)
    (he : X^2 = A^2+(D^2-B^2)*Z) (Y : ℂ) :
    (X/D*Y)^2 = (B/D)^2*(A/B*Y)^2+(1-(B/D)^2)*(Z*Y^2) := by
  simp only [mul_pow,div_pow,he]
  field_simp
  ring

theorem PhysicalPair.cubic_square (h : PhysicalPair p x z t U V)
    (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    cubicGap p x z t U V ^ 2 =
      (↑(Density.share p x z^2):ℂ)*phaseShort p x t^2+
      (↑(1-Density.share p x z^2):ℂ)*phaseUnit (2*saddleLoss p x*t) := by
  have he := cubic_gap_square (Complex.ofReal_ne_zero.mpr (Density.gap_pos hx hz).ne')
    (Complex.ofReal_ne_zero.mpr (Density.words_pos hp hx hu).ne') (h.discriminant hx hz)
    (phaseUnit (-(1+Density.mean p x)*t))
  rw [phase_power,Nat.cast_ofNat,← phase_join,
    show (p:ℝ)*t+2*(-(1+Density.mean p x)*t)=2*saddleLoss p x*t by
      unfold saddleLoss Density.cost; ring] at he
  change _ = (↑((Density.words p x/Density.gap p z x)^2):ℂ)*phaseShort p x t^2+
    (↑(1-(Density.words p x/Density.gap p z x)^2):ℂ)*phaseUnit (2*saddleLoss p x*t)
  push_cast
  exact he

end Patterns.Weighted.AxisFlow
