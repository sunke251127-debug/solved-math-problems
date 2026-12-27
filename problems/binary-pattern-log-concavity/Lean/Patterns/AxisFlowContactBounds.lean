import Patterns.AxisFlowRemaining
import Patterns.AxisFlowShortGap
import Patterns.AxisFlowQuadraticCap

/-!
# Simultaneous restrictions on a high-score contact

The restrictions keep the same center and the same
weight. They apply in every orientation, even when the
lower cutoff on width is smaller than the actual width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint LongPattern LastShift CriticalOrder Filter Set

variable {P K J : ℕ} {c : Center} {a b d z : ℝ}

def Bounds (P K : ℕ) (z : ℝ) (c : Center) : Prop :=
  55 ≤ c.p ∧ 278 ≤ c.k ∧ 2*c.k+c.p ≤ c.n+2 ∧ 0 < Space.coeff c c.k 1 ∧
    (ShortWord c → z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2)) ∧
    (LongWord c → c.p=P ∧ slotsAt c%2=1 ∧ 506 < z/(c.p:ℝ)^2 ∧
      P < 32*(firstOddAtLeast K+1) ∧
      (orderAt c-1)*(c.p-1)*(c.p-3) < 12*usable c ∧
      (slotsAt c-firstOddAtLeast K)*(c.p-1)*(c.p-3) < 48*(slotsAt c+4))

theorem point_bounds {s : Side} (hp : 1 ≤ P) (hk : 278 ≤ K) (hl : 55 ≤ c.p)
    (h : Point P K s z c) : Bounds P K z c := by
  have hk' : 1 ≤ K := by omega
  have hc := h.2.2.1.1
  have hz := h.1.1
  have hg := h.2.2.1.2.2.le
  obtain ⟨hs,hn,ht⟩ := long_center hp hk hc hz hl hg
  refine ⟨hl,hs,hn,ht,fun hw => short_contact hp hc hl hs hw hz hg,?_⟩
  intro hw
  obtain ⟨he,ho,hu⟩ := long_contact hp hk' hc hl hs hz hg hw
  exact ⟨he,ho,hu,hc.1.trans_lt (long_width hp hk' hc hw hz hg),
    long_lower hp hk' hc (by omega) hw hz hg,excess_odd hp hk' hc (by omega) hw hz hg⟩

end Patterns.Weighted.AxisFlow
