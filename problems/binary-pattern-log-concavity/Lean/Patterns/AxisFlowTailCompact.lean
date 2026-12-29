import Patterns.AxisFlowHighCutoff

/-!
# High actual scores at small widths

Apply the compact integral test at a single center.
The large integer is the actual score of this center.
The starting score can be as small as one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem compact_above_one (hc : c.p ≤ 54) (hh : 1000000000000000000 ≤ c.k)
    (hz : 1 < z) (ht : z < 1187800) (hn : c.n < 163*c.k) (hr : Supported c z) :
    1 < c.gap z := by
  by_contra! hg
  have hw := zero_lt_one.trans hz
  obtain ⟨x,hx,_⟩ := full_radius hw hr
  have hs : CompactScan c z x :=
    ⟨hc,hh,hz,ht,hn,hr,hx,hx.radius_bound hw hn,
      fun hp => compact_share hp hx.1.1 hx.1.2 hw ht.le,
      fun hp => hx.one_reserve hp hh hn hw ht.le hr,
      hx.profile_excess hw hc hn ht.le,
      hg,fun hp => hx.one hp hh hz.le ht.le hg,
      fun hp => hx.two hp hh hw ht.le hg,
      fun hp => hx.three hp hh hw ht.le hg,
      fun hp => hx.four hp hc hh hw ht.le hg,
      fun hp => hx.five hp hc hh hw ht.le hg,
      hx.test_neg hh hw hr.2.1 zero_le_one le_rfl hg⟩
  exact hs.impossible

theorem compact_score (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : c.p ≤ 54) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z < 1187800) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  rcases le_or_gt z 1 with hu|hu
  · exact unit_strict hp hk ⟨hz,hu⟩ c hc hi
  by_cases hl : DeepWord c
  · exact deep_compact_long hp hk hc hh hl hu.le (by linarith only [ht])
  have hs := deep_size hw hl
  by_contra! hg
  have he := compact_above_one hw hh hu ht (by omega) (supported hz hi hg)
  exact he.not_ge (hg.trans (by simpa using (reference_lt P K 0 z).le))

end Patterns.Weighted.AxisFlow
