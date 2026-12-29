import Patterns.AxisFlowBroadNear

/-!
# The displacement of the linear coefficient

Each centered factor is close to one at quadratic
order. Only the drift contributes at first order.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem BroadWindow.ordinary (h : BroadWindow c z x b m) (ht : 0 ≤ t) :
    let d := (m:ℝ)*t
    BroadNear (phaseOne c.p x (Density.share c.p x z) t) (d^2+d/2) (9/8*d^2) := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh h.data.weight
  have hg := broad_geometric hx hh h.free ht
  have hj := broad_truncated hp hx hh h.free h.width ht
  have hv := ((phase_geo_control hx hh t).mul (phase_short_control hp hx hh t)).2
  have ha : ‖phaseGeo x t*phaseShort c.p x t-1‖ ≤ ((m:ℝ)*t)^2 := by
    linarith only [hv,hg.small,hj.small]
  have hd : |(Density.share c.p x z-1)*saddleLoss c.p x*t| ≤ (m:ℝ)*t/2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonpos (sub_nonpos.mpr hf.le)]
    have hm := broad_loss hp hx hh h.width
    linarith only [mul_le_mul_of_nonneg_right hm ht,
      mul_nonneg (mul_nonneg he.le (abs_nonneg (saddleLoss c.p x))) ht]
  exact (BroadNear.rotate ha hd).weaken le_rfl (le_of_eq (by ring))

theorem broad_linear (hp : PhasePair p x e t A B) (he : 0 < e) (hf : e < 1)
    (hh : BroadNear (phaseOne p x e t) a b) :
    ‖A+B-↑(1-waveRatio e:ℝ)‖ ≤ a ∧ |(A+B-↑(1-waveRatio e:ℝ)).re| ≤ b := by
  obtain ⟨hw,hq⟩ := wave_ratio_range he hf
  have hn := (sub_pos.mpr hq).le
  have hl : 1-waveRatio e ≤ 1 := by linarith only [hw]
  rw [← hp.lin,phaseLinear,show (↑(1-waveRatio e:ℝ):ℂ)*phaseOne p x e t-↑(1-waveRatio e:ℝ) =
    (↑(1-waveRatio e:ℝ):ℂ)*(phaseOne p x e t-1) by ring]
  rw [norm_mul,Complex.norm_of_nonneg hn,Complex.re_ofReal_mul,abs_mul,abs_of_nonneg hn]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hl).trans hh.1,
    (mul_le_of_le_one_left (abs_nonneg _) hl).trans hh.2⟩

end Patterns.Weighted.AxisFlow
