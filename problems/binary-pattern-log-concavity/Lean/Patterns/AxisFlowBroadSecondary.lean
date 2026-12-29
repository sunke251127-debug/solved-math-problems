import Patterns.AxisFlowBroadOutside

/-!
# Damping the secondary root on the inner arc

When the variance contribution is below one quarter
of the share, estimate the product of the two roots.
Otherwise the free geometric factor suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_product (ha : ‖A-1‖ ≤ 2*v/3) (hb : ‖B‖ ≤ 1) (hc : ‖A*B‖ ≤ 1-e)
    (hv : v ≤ e/4) : ‖B‖ ≤ 1-5*e/6 := by
  have hh := norm_add_le (A*B) (B-A*B)
  rw [show A*B+(B-A*B)=B by ring] at hh
  have hd : ‖B-A*B‖ ≤ 2*v/3 := by
    rw [norm_sub_rev,show A*B-B=(A-1)*B by ring,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha
  linarith only [hh,hc,hd,hv]

theorem BroadWindow.secondary (h : BroadWindow c z x b m) (ht : 0 ≤ t)
    (hp : |t| ≤ π) (hl : (m:ℝ)*t ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖B‖ ≤ 1-Density.share c.p x z/100 ∧ pulseGain c.p x z/2 ≤ ‖A-B‖ := by
  obtain ⟨hx,hh⟩ := h.data.center.1
  have hz := h.data.weight
  have hw : 0 < c.p := c.hp
  obtain ⟨he,hf⟩ := Density.share_bounds hw hx hh hz
  have hm := (wave_ratio_range he hf).1
  have hv := h.small_angle hl ht
  obtain ⟨ha,_,hd⟩ := hq.distance hw hx hh he hf (by linarith only [hv,hm])
  have hb := (hq.cut hw hx hh hz).2
  refine ⟨?_,hd⟩
  by_cases hs : t^2*Density.spread c.p x (Density.share c.p x z) ≤ Density.share c.p x z/4
  · have hc := phase_constant_le hx hh he hf c.p t
    rw [hq.const,norm_neg] at hc
    have hn := hc.trans (div_le_self (sub_nonneg.mpr hf.le) (by linarith only [he]))
    linarith only [he,broad_product ha (hb.trans (wave_decay hh (arc_norm hx.le t)).2) hn hs]
  have h₁ := mul_le_mul_of_nonneg_left (broad_spread hw hx hh h.width he hf) (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) he.le
  have h₃ : Density.share c.p x z/10 ≤ phaseVar x*t^2 := by
    linarith only [h₁,h₂,hs,he]
  linarith only [hb,he,angle_geo hx hh hp (by positivity) (by linarith only [hf]) h₃]

end Patterns.Weighted.AxisFlow
