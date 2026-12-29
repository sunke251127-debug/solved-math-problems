import Patterns.AxisFlowCubicBend

/-!
# Summing the two centered errors

The exact line splits into a free and an ordinary
contribution. Their coefficients match the speed and
the bend used in the nine target integrals.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure Finset

variable {p k r n j : ℕ} {c : Center} {x z t u v w a b q e d g y l s : ℝ}
  {X Y A B D U V F J Z : ℂ}

theorem cubic_mark_eq (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (t : ℝ) (U V : ℂ) :
    waveJ p x (arcPoint x t)/(U-V) =
      (saddleTilt p x:ℂ)*((Density.share p x z:ℂ)*
        (cubicRatio p x z t U V*cubicMark p x t)) := by
  have hg := Complex.ofReal_ne_zero.mpr (Density.gap_pos (p:=p) hx hz).ne'
  have hw := Complex.ofReal_ne_zero.mpr (Density.words_pos hp hx hu).ne'
  rw [tile_mark,cubicRatio,cubicMark,
    show Density.share p x z=Density.words p x/Density.gap p z x from rfl,Complex.ofReal_div]
  rw [div_eq_mul_inv _ (U-V),div_eq_mul_inv _ (U-V)]
  field_simp <;> ring

theorem cubic_add (X Y : ℂ) (a v b e w d t : ℝ) :
    cubicError (↑a*X+↑a*((e:ℂ)*Y)) (a*v+a*(e*w)) (a*(b+e*d)) t =
      ↑a*(cubicError X v b t+↑e*cubicError Y w d t) := by
  unfold cubicError
  push_cast
  ring

theorem SaddlePoint.cubic_line_eq (h : SaddlePoint c z x) (t : ℝ) (U V : ℂ) :
    cubicError (waveLine c.p x (arcPoint x t) (U-V)) (-slopeBeta c z x) (-slopeBend c z x) t =
      ↑(saddleTilt c.p x)*(cubicError (waveDelta x (arcPoint x t)) (phaseVar x) (cubicFree x) t+
        ↑(Density.share c.p x z)*cubicError (cubicRatio c.p x z t U V*cubicMark c.p x t)
          (Density.variance c.p x) (cubicOrdinary c.p x z) t) := by
  rw [waveLine,cubic_mark_eq (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight,
    slopeBeta,← mark_speed,markVar,← h.cubic_bend,cubic_add]

end Patterns.Weighted.AxisFlow
