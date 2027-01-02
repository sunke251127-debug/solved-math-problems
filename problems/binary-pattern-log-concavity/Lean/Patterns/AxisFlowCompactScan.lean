import Patterns.AxisFlowTestContact
import Patterns.AxisFlowSmallReserve
import Patterns.AxisFlowEdgeSpacing
import Patterns.AxisFlowUnarySpeed
import Patterns.AxisFlowEntryAlternatives

/-!
# The finite comparison left in the compact range

All quantities in the negative integral are determined
by the actual row, the weight and its unique saddle.
The width-one and larger-width share estimates are
recorded separately for use at small radii.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

structure CompactScan (c : Center) (z x : ℝ) : Prop where
  small : c.p ≤ 54
  large : 1000000000000000000 ≤ c.k
  lower : 1 < z
  upper : z < 1187800
  short : c.n < 163*c.k
  support : Supported c z
  center : SaddleAt c z x
  radius : x ≤ 163/164
  share : 2 ≤ c.p → 1/2200 ≤ Density.share c.p x z
  first : c.p = 1 → 99999999/100000000 ≤ (slotsAt c:ℝ)*Density.share 1 x z
  excess : 1+3/5000000 < Density.profile c.p x z
  ceiling : c.gap z ≤ 1
  one : c.p = 1 → 3*c.k+6000 < 2*c.n ∧ 1199 < waveSD c z x^2
  two : c.p = 2 → 2*c.k+100000 < c.n ∧ 49000 < waveSD c z x^2
  three : c.p = 3 → 2*c.k+100000 < c.n ∧ 49000 < waveSD c z x^2
  four : 4 ≤ c.p → spaced c z x 4000 1300
  five : 5 ≤ c.p → spaced c z x 10000000 3000000
  negative : testAt c z x 1 < 0

theorem compact_scan (hk : 1000000000000000000 ≤ K) (hc : c.p ≤ 54)
    (hz : 1 < z) (ht : z < 1187800) (h : boundedEntry P K c z) :
    ∃ x, CompactScan c z x := by
  have hw := zero_lt_one.trans hz
  have hr := h.1.1.rows
  have hh := hk.trans h.1.1.2.2.1.1.2
  have hn := h.2.2.2
  have hg : c.gap z ≤ 1 := by
    rw [h.1.1.2.2.1.2.2]
    simpa using (reference_lt P K 0 z).le
  obtain ⟨x,hx,_⟩ := full_radius hw hr
  exact ⟨x,hc,hh,hz,ht,hn,hr,hx,hx.radius_bound hw hn,
    fun hp => compact_share hp hx.1.1 hx.1.2 hw ht.le,
    fun hp => hx.one_reserve hp hh hn hw ht.le hr,
    hx.profile_excess hw hc hn ht.le,
    hg,fun hp => hx.one hp hh hz.le ht.le hg,
    fun hp => hx.two hp hh hw ht.le hg,
    fun hp => hx.three hp hh hw ht.le hg,
    fun hp => hx.four hp hc hh hw ht.le hg,
    fun hp => hx.five hp hc hh hw ht.le hg,
    hx.test_neg hh hw hr.2.1 zero_le_one le_rfl hg⟩

end Patterns.Weighted.AxisFlow
