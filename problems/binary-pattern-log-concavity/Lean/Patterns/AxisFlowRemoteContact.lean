import Patterns.AxisFlowRemoteRatio

/-!
# Two remaining kinds of small actual patterns

For the entry case keep the very small reference
slope. For the exit case keep the remote weight bound
and the stronger upper bound on the actual score.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint LongPattern LastShift CriticalOrder Filter Set

variable {P K J j n i p : ℕ} {c : Center} {x y z w a b u v d s : ℝ}

def compactEntry (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  Point P K .left z c ∧ z < 1530650 ∧ 1-2/10^12 < c.gap z ∧ fall c.gap z < 1/10^12

def remoteExit (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  Point P K .right z c ∧ 10^32 < z/(P:ℝ)^2 ∧ c.gap z < 137/1000 ∧ 1/4 < fall c.gap z

theorem compact_entry (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (he : Edge P K J .left z c)
    (hz : z ≤ b) (hb : 0 < b)
    (hl : b < 506*((max P 55:ℕ):ℝ)^2) (hs : drop P (firstOddAtLeast K) b < 3/100)
    (ha : 0 < firstCoeff P (firstOddAtLeast K) z) :
    c.p < 55 ∧ compactEntry P K c z := by
  have hk' : 1 ≤ K := by omega
  have hk'' : 278 ≤ K := by omega
  have h := he.point hp hk' hj
  have hf := (he.before hp hk' hz).1.trans_lt (precise_drop hp (by omega : 90000 ≤ K) hb hl.le)
  have hw : c.p < 55 := by
    by_contra! hw
    have ht := front_test hp hk'' hj hw he hz hl hs
    have hr := point_bounds hp hk'' hw h
    have hh : Tight P K z c :=
      ⟨hr,.inl ⟨h,ht,fun h' => ht.1.not_ge (hr.2.2.2.2.2 h').2.2.1.le⟩⟩
    exact hh.impossible hp hk ha.le (.inl hf)
  have hu := hz.trans_lt hl
  refine ⟨hw,h,?_,(remote_high hp hk (zero_lt_one.trans (h.arithmetic hp hk').2)
    hu.le).trans_le h.2.2.1.2.2.ge,hf⟩
  have ht : P ≤ 55 := h.2.2.1.1.1.trans hw.le
  rw [max_eq_right ht,Nat.cast_ofNat] at hu
  linarith only [hu]

end Patterns.Weighted.AxisFlow
