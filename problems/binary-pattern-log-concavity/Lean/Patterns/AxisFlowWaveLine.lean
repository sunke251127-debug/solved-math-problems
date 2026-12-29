import Patterns.AxisFlowWavePair

/-!
# The varying part of the rate on the positive branch

Divide the centered mark by the root difference.
On the real radius this contributes exactly the
monomer part of the rate difference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveLine (p : ℕ) (x : ℝ) (X D : ℂ) :=
  (saddleTilt p x:ℂ)*waveDelta x X + waveJ p x X/D

theorem wave_line_formula (hd : 0 < saddleLoss p x) (z u : ℝ) :
    saddleRate p z (saddleTilt p x) u-saddleRate p z (saddleTilt p x) x =
      saddleTilt p x*(Density.geom u-Density.geom x) +
        saddleTilt p x*(Density.mean p u-Density.mean p x)*Density.share p u z := by
  rw [saddle_level hd]
  have ht := saddle_tilt hd
  unfold saddleLoss at ht
  unfold saddleRate AxisPressure.speed Density.slope
  linarith only [ht,congrArg (fun t => t*Density.share p u z) ht]

theorem wave_line_real (hp : 0 < p) (hd : 0 < saddleLoss p x)
    (hu : 0 < u) (hv : u < 1) (z : ℝ) :
    waveLine p x u (Density.gap p z u) =
      (↑(saddleRate p z (saddleTilt p x) u-saddleRate p z (saddleTilt p x) x):ℂ) := by
  rw [waveLine,waveDelta,wave_g_real,wave_j_real hp hu hv,wave_line_formula hd,
    show Density.share p u z = Density.words p u/Density.gap p z u from rfl]
  push_cast
  ring

def waveMain (d : ArcSide) (c : Center) (z x : ℝ) (X D : ℂ) :=
  (slotsAt c:ℂ)*waveLine c.p x X D+waveShift d c z x X

theorem SaddlePoint.wave_main_real (h : SaddlePoint c z x) (d : ArcSide)
    (hu : 0 < u) (hv : u < 1) :
    waveMain d c z x u (Density.gap c.p z u) = (h.leadingRate d u:ℂ) := by
  rw [waveMain,wave_line_real (show 0 < c.p from c.hp) h.loss hu hv,h.leadingRate_eq]
  simp only [saddleJet,waveShift,← ArcSide.translate_eq]
  push_cast
  ring

end Patterns.Weighted.AxisFlow
