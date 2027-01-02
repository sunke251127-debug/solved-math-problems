import Patterns.AxisFlowEntryQuadratic

/-!
# Identifying the trial share

The root of the deflated polynomial is strictly
positive. Thus multiplying back by the square of
the radius does not change the selected branch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem entry_share (hz : 0 < z) (hx : 0 < x) (ht : x < 1)
    (he : entryTest z x=0) : Density.share 55 x z = 3493/4000 := by
  have hw := Density.words_pos (by decide : 0 < 55) hx ht
  have hd : 0 < Density.gap 55 z x := Density.gap_pos hx hz
  have hu : 4*z*x^55*(3493/4000)^2 = (1-(3493/4000)^2)*Density.words 55 x^2 := by
    have hn := sub_pos.mpr ht
    rw [show Density.words 55 x^2=(x*(1-x^55))^2/(1-x)^2 by rw [Density.words,div_pow],
      ← mul_div_assoc,eq_div_iff (by positivity)]
    unfold entryTest at he
    conv_lhs => rw [show x^55=x^53*x^2 by rw [← pow_add]]
    linarith only [congrArg (fun a : ℝ => a*x^2) he]
  have hh := saddle_identity 55 hx hz
  change Density.words 55 x / Density.gap 55 z x = 3493/4000
  rw [div_eq_div_iff hd.ne' (by norm_num)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  linarith only [hu,hh]

end Patterns.Weighted.AxisFlow
