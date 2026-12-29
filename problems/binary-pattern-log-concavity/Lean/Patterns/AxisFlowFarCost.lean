import Patterns.AxisFlowFarOutside

/-!
# Integrated cost of the two discarded pieces

To absorb the length of the integration interval on
the outer arc, compare r with the height times σ².
The secondary-root estimate only needs σ ≤ r.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_outer_scalar (hv : 0 ≤ v) (hh : 0 ≤ H)
    (ha : 3000000000000 < a) (hs : v ≤ 10*a) (hr : R ≤ H*v^2) :
    v*π*(12*R*farDecay (a/1000000)) ≤ H/10^12 := by
  have hp : 0 ≤ farDecay (a/1000000) := (Real.exp_pos _).le
  have hd := far_decay (by linarith only [ha] : 100000 ≤ a/1000000)
  have hf : v*π*R ≤ 4000*(H*a^3) := by
    have hn := mul_le_mul_of_nonneg_left hr hv
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hs 3) hh
    have hu := mul_le_mul_of_nonneg_left hn Real.pi_pos.le
    linarith only [hu,ht,mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (show 0 ≤ H*v^3 by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hf hp,mul_le_mul_of_nonneg_left hd hh,hh]

theorem FarCandidate.outer_cost (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) :
    pulseEnd c z x*farOutside c x ≤ Density.profile c.p x z/10^12 :=
  far_outer_scalar (h.data.center.pulse_sd h.data.weight).le hw.height
    h.space.2.1 (h.deviation hm hw).2 h.data.absorb

theorem FarCandidate.inner_cost (h : FarCandidate P K c z x b) (hm : m ≤ 164)
    (hw : BroadWindow c z x b m) (hs : 100000 ≤ (slotsAt c:ℝ)*Density.share c.p x z) :
    pulseEnd c z x*farInside c z x ≤ 1/10^12 := by
  have hv := (h.data.center.pulse_sd h.data.weight).le
  have hl : pulseEnd c z x ≤ 4*(slotsAt c:ℝ) := by
    rw [pulseEnd]
    linarith only [(h.deviation hm hw).1,mul_le_mul_of_nonneg_left Real.pi_lt_four.le hv]
  have hn : 0 ≤ farInside c z x := by unfold farInside farDecay; positivity
  apply (mul_le_mul_of_nonneg_right hl hn).trans
  unfold farInside
  linarith only [far_cost (slots_pos c).le h.share_bounds.1 hs]

end Patterns.Weighted.AxisFlow
