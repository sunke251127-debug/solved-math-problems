import Patterns.AxisFlowCubicMain

/-!
# The extra terms of the rate amplitude

Remove the quadratic rate contribution first. The
remaining three terms vanish at the center, even
when the boundary is nonzero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

def centralNoise (c : Center) (z x t : ℝ) (U V : ℂ) :=
  (↑(waveExtra c)*((saddleTilt c.p x:ℂ)*waveDelta x (arcPoint x t)))*(U+boundary c)+
  (waveEdge c z x:ℂ)*(U-Density.root c.p z x)+
  waveJ c.p x (arcPoint x t)/(U-V)*(U-arcStep c.p (arcPoint x t)/(U-V)*(U+boundary c))

theorem central_amp (o : ArcSide) (c : Center) (z x t : ℝ) (U V : ℂ) :
    waveAmp o c z x (arcPoint x t) (U-V) U =
      waveMain o c z x (arcPoint x t) (U-V)*(U+boundary c)+centralNoise c z x t U V := by
  rw [waveAmp,waveOffset,centralNoise]
  ring

theorem central_noise_cost {H G : ℂ} (hn : 0 ≤ v) (hr : 0 ≤ w)
    (ha : ‖A‖ ≤ w) (hd : ‖A-(w:ℂ)‖ ≤ v*w)
    (hh : ‖H‖ ≤ 4*v) (hj : ‖J‖ ≤ 3*v) (he : ‖G‖ ≤ 3) (hl : ‖B‖ ≤ 2) (k : ℕ) :
    ‖H*(A+k)+G*(A-w)+J*(A-B*(A+k))‖ ≤ 16*v*(w+k) := by
  have hb : ‖A+(k:ℂ)‖ ≤ w+k := by
    simpa only [Complex.norm_natCast] using (norm_add_le A (k:ℂ)).trans (add_le_add ha le_rfl)
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_mul,norm_mul,norm_mul]
  linarith only [mul_le_mul hh hb (norm_nonneg _) (by positivity),
    mul_le_mul he hd (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3),
    mul_le_mul hj (second_bracket ha hl k) (norm_nonneg _) (by positivity),
    mul_nonneg hn (Nat.cast_nonneg (α:=ℝ) k)]

end Patterns.Weighted.AxisFlow
