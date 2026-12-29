import Patterns.AxisFlowFarSecondary

/-!
# Raising the secondary root to the slot power

The quadratic error of the log-ratio estimate
is absorbed using the small total share. Keep
the slot correction explicit in the Gaussian.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

def farDamp (c : Center) (z x : ℝ) :=
  Real.exp (-(2*((slotsAt c:ℝ)-1)*Density.share c.p x z))

theorem far_ratio_exp (he : 0 < e) :
    waveRatio e ≤ Real.exp (-(2*e)+2*e^2) := by
  rw [waveRatio,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*e)+2*e^2))
    (by positivity : 0 ≤ 1+e),pow_nonneg he.le 3]

theorem far_power_exp (hr : 1 ≤ r) (he : 0 < e) (hu : e ≤ 1/10^13)
    (hs : (r:ℝ)*e ≤ 100000) (ha : 0 ≤ a)
    (hb : a ≤ waveRatio e*(1-d*(u^2/(r:ℝ)))) :
    a^(r-1) ≤ Real.exp (-(2*((r:ℝ)-1)*e))*
      Real.exp (1/10^6-d*u^2+d*(u^2/(r:ℝ))) := by
  have ht : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hf : e < 1 := by linarith only [hu]
  have hx : 1-d*(u^2/(r:ℝ)) ≤ Real.exp (-(d*(u^2/(r:ℝ)))) := by
    linarith only [Real.add_one_le_exp (-(d*(u^2/(r:ℝ))))]
  have hd := mul_le_mul_of_nonneg_left hx (wave_ratio_range he hf).1.le
  have hh := mul_le_mul_of_nonneg_right (far_ratio_exp he)
    (Real.exp_pos (-(d*(u^2/(r:ℝ))))).le
  apply (pow_le_pow_left₀ ha (hb.trans (hd.trans hh)) (r-1)).trans
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,
    Nat.cast_sub hr,Nat.cast_one]
  linarith only [sq_nonneg e,hu,mul_le_mul_of_nonneg_right hs he.le,
    congrArg (fun y => d*y) (mul_div_cancel₀ (u^2) ht.ne')]

theorem FarShort.power (h : FarShort P K c z x b)
    (hu : 0 ≤ u) (hl : 164*(u/waveSD c z x) ≤ 1/20)
    (hq : PhasePair c.p x (Density.share c.p x z) (u/waveSD c z x) A B)
    (hd : 0 ≤ d) (hc : d+11*(164*(u/waveSD c z x))^2+4/10^8 ≤ 1/2) :
    ‖B^(slotsAt c-1)‖ ≤ farDamp c z x*
      Real.exp (1/10^6-d*u^2+d*(u^2/(slotsAt c:ℝ))) := by
  have hh := h.second (div_nonneg hu (h.data.center.pulse_sd h.data.weight).le) hl hq hd hc
  have hk := h.data.large.trans (slot_range c).1
  have he := (Density.share_bounds (show 0 < c.p from c.hp) h.data.center.1.1
    h.data.center.1.2 h.data.weight).1
  rw [h.data.standard] at hh
  rw [norm_pow]
  exact far_power_exp (by omega) he h.tiny (h.short_small_share h.short).1.le (norm_nonneg _) hh

end Patterns.Weighted.AxisFlow
