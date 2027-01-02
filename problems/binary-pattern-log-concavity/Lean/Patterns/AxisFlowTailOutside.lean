import Patterns.AxisFlowTailNegative

/-!
# Long words away from the first retained odd score

The long-word index estimate cannot hold when
the actual score is very large compared with the
cutoff. The alternative short-word argument then
works on both sides of the switch.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_saddle (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : 55 ≤ c.p) (hh : 1000000000000000000 ≤ c.k)
    (hs : 2*K ≤ c.k) (hz : 0 < z) (hi : 0 < c.row z c.k)
    (hg : c.gap z ≤ reference P K z) : ∃ x, ∃ h : SaddlePoint c z x, h.range := by
  apply below_saddle hp hk hc hw (by omega) hz _ hi hg
  unfold Below
  by_contra! hl
  rcases le_total (usable c) ((3*slotsAt c+4)*c.p) with hu|hu
  · exact hg.not_gt (central_strict hp hk hc hw (by omega) hl hu hz.le)
  have ho := (long_contact hp hk hc hw (by omega) hz.le hg hu).2.1
  have ht := index_cap hp hk hc (by omega) hu ho hz.le hg
  have hl' := Nat.mul_le_mul_right (slotsAt c-firstOddAtLeast K)
    (show 165 ≤ 3*c.p by omega)
  have hr := (slot_range c).1
  have hj := odd_le_succ K
  omega

theorem tail_wide (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 11990)
    (hr : Density.Barrier.Region P K) (hc : c.fits P K)
    (hw : 55 ≤ c.p) (hh : 1000000000000000000 ≤ c.k)
    (hs : K*P ≤ 268*c.p) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  rcases le_or_gt z 1 with ht|ht
  · exact unit_strict hp hk ⟨hz,ht⟩ c hc hi
  by_contra! hg
  obtain ⟨x,H,hx⟩ := tail_saddle hp hk hc hw hh (by omega) (zero_lt_one.trans ht) hi hg
  rcases le_total (z/(c.p:ℝ)^2) 2000 with hl|hl
  · exact hg.not_gt (H.tail_strict hx hp hk hu hc.1 hh hl (.inl hr) hi)
  have hm := H.tail_floor hx hh
  rw [H.score_eq hi] at hm
  exact hg.not_gt ((tail_negative hp hk hc.1 hs hz hl).trans hm)

end Patterns.Weighted.AxisFlow
