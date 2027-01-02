import Patterns.AxisFlowBroadRoot

/-!
# Damping the inner leading root

The same exponential also bounds the model base.
The loss of up to two slots is allowed so that
a second order power estimate can use this result.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def broadBase (v : ℝ) := Real.exp (-(7/20)*v)

theorem broad_damp (hv : 0 ≤ v) (hh : v ≤ 1/100) (hl : d ≤ 1/20)
    (ha : ‖A-1+↑(v/2:ℝ)‖ ≤ 8/3*d*v) :
    ‖A‖ ≤ broadBase v ∧ ‖(Real.exp (-(v/2)):ℂ)‖ ≤ broadBase v := by
  constructor
  · have he : A = (A-1+↑(v/2:ℝ))+(↑(1-v/2:ℝ):ℂ) := by push_cast; ring
    have hn := norm_add_le (A-1+↑(v/2:ℝ)) (↑(1-v/2:ℝ):ℂ)
    rw [← he,Complex.norm_of_nonneg (by linarith only [hh] : 0 ≤ 1-v/2)] at hn
    unfold broadBase
    linarith only [hn,ha,hv,mul_le_mul_of_nonneg_right hl hv,Real.add_one_le_exp (-(7/20)*v)]
  rw [broadBase,Complex.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  linarith only [hv]

theorem broad_power_decay (hr : 100 ≤ r) (hn : r ≤ n+2) (hv : 0 ≤ v) (he : (r:ℝ)*v=u^2) :
    broadBase v^n ≤ bellWeight u := by
  have hm : (100:ℝ) ≤ r := by exact_mod_cast hr
  have hk : (r:ℝ) ≤ n+2 := by exact_mod_cast hn
  rw [broadBase,← Real.exp_nat_mul,bellWeight,Real.exp_le_exp]
  linarith only [he,mul_le_mul_of_nonneg_right hm hv,mul_le_mul_of_nonneg_right hk hv,hv]

theorem BroadWindow.power_decay (h : BroadWindow c z x b m) (hu : 0 ≤ u)
    (hl : (m:ℝ)*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B) :
    ‖A^(slotsAt c-1)‖ ≤ bellWeight u := by
  have ht := div_nonneg hu (h.data.center.pulse_sd h.data.weight).le
  have hk := h.data.large.trans (slot_range c).1
  have hv := h.small_angle hl ht
  have ha := (h.root ht hl hq).1
  rw [h.data.standard] at hv ha
  have hd := (broad_damp (by positivity) hv hl ha).1
  have he := mul_div_cancel₀ (u^2) (slots_pos c).ne'
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
    (broad_power_decay (by omega) (by omega) (by positivity) he)

end Patterns.Weighted.AxisFlow
