import Patterns.AxisFlowTinyDrift

/-!
# Combining the cost of the two phase shifts

Charge the entire error to half the variance, including
the factor 1 + q from the unperturbed root separation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {p k n j r i : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L : ℝ}
  {X Y Z U V F D G A B : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem tiny_price (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hw : q ≤ 1) (ha : |a| ≤ l) (hb : |b| ≤ l)
    (hs : (1-q)*a^2+q*b^2 = (1+q)*d) (hl : l*d ≤ d+g/5)
    (hv : g+d ≤ v) (hu : v ≤ 1/100) :
    (1-q)*tinyPrice g a+q*tinyPrice g b ≤ (1+q)*v/2 := by
  have hm := tiny_first hq hw hs (by linarith only [hg,hv,hu])
  have hn := tiny_third hq hw hs ha hb hl
  have h₀ : 0 ≤ 1+q := by positivity
  unfold tinyPrice
  linarith only [hn,mul_le_mul_of_nonneg_left hm hg,mul_le_mul_of_nonneg_left hv h₀,
    mul_nonneg h₀ hd,mul_nonneg h₀ hg,mul_nonneg hq hg]

theorem CompactScan.tiny_price (h : CompactScan c z x) (hu : x ≤ 1/1000000000) :
    let e := Density.share c.p x z
    let d := saddleLoss c.p x
    (1-waveRatio e)*tinyPrice (phaseVar x) ((e-1)*d)+
      waveRatio e*tinyPrice (phaseVar x) (2*e*d) ≤
        (1+waveRatio e)*Density.spread c.p x e/2 := by
  obtain ⟨hx,hh⟩ := h.center.1
  have hz := h.data.weight
  have hp : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hh hz
  obtain ⟨hq,hw⟩ := wave_ratio_range he hf
  obtain ⟨hd,hv⟩ := tiny_floor hp hx hh he hf
  obtain ⟨l,ha,hb⟩ := tiny_scale hp h.small hx hu hz h.upper.le
  have hc := (angle_spread_share hp h.small hx hu h.lower h.upper.le).2
  refine AxisFlow.tiny_price (outer_var_pos hx hh).le hd hq.le hw.le ?_ ?_ (tiny_second he c.p x) hb hv hc
  · rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hf.le)]
    linarith only [ha,mul_nonneg he.le (abs_nonneg (saddleLoss c.p x)),abs_nonneg (saddleLoss c.p x)]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Density.share c.p x z)]
  linarith only [ha,mul_le_mul_of_nonneg_right hf.le (abs_nonneg (saddleLoss c.p x))]

end Patterns.Weighted.AxisFlow
