import Patterns.AxisFlowAngleOther

/-!
# Two exponential bounds on the full semicircle

For the leading branch the exponent depends on
the standardized angle. For the other branch the
total variance itself appears in the exponent.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_power (hr : 13 ≤ r) (hh : a ≤ 1-v)
    (ha : 0 ≤ a) (hw : w ≤ ((r:ℝ)-1)*v) : a^(r-1) ≤ Real.exp (-w) := by
  have ht := Real.add_one_le_exp (-v)
  apply (pow_le_pow_left₀ ha (show a ≤ Real.exp (-v) by linarith only [hh,ht]) (r-1)).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  linarith only [hw]

theorem CompactScan.powers (h : CompactScan c z x) (hu : x ≤ 1/1000000000)
    (ht : |t| ≤ π) (q : PhasePair c.p x (Density.share c.p x z) t A B) :
    ‖A^(slotsAt c-1)‖ ≤ Real.exp (-((waveSD c z x*t)^2/13)) ∧
    ‖B^(slotsAt c-1)‖ ≤ Real.exp (-(waveSD c z x^2/10)) ∧
    pulseGain c.p x z/2 ≤ ‖A-B‖ := by
  have hx := h.center.1.1
  have hz := h.data.weight
  have hp : 0 < c.p := c.hp
  have hy := h.center.1.2
  have hk := h.large.trans (slot_range c).1
  have hr : 13 ≤ slotsAt c := by omega
  have hr' : (13:ℝ) ≤ slotsAt c := by exact_mod_cast hr
  have ha := (q.tiny hp h.small hx hu hz h.upper.le ht).1
  obtain ⟨hb,hd⟩ := q.secondary hp h.small hx hu h.lower h.upper.le ht
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hy hz
  have hg := Density.spread_pos hp hx hy he hf
  have hl := (angle_spread_share hp h.small hx hu h.lower h.upper.le).1
  rw [norm_pow,norm_pow,mul_pow,h.center.total_spread hz]
  refine ⟨angle_power hr ha (norm_nonneg _) ?_,
    angle_power hr hb (norm_nonneg _) ?_,hd⟩
  · linarith only [mul_le_mul_of_nonneg_right hr' (mul_nonneg (sq_nonneg t) hg.le)]
  linarith only [mul_le_mul_of_nonneg_left hl (slots_pos c).le,
    mul_le_mul_of_nonneg_right hr' he.le,he]

end Patterns.Weighted.AxisFlow
