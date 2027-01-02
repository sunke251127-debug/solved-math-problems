import Patterns.LocalCuts
import Patterns.AxisSplits

/-!
# A single split for every comparison

Even when testing every finite position of length at most N,
it suffices to take the last block of the extra pattern to have
length one. No reduction of the four orientations is made.
-/

noncomputable section
namespace Patterns.Weighted.LocalAxis
open Joint Axis Set

def rep (c : Center) : Center :=
  ⟨c.base,c.start,c.p,0,c.n,c.k,c.hp,c.hn,c.hk⟩

def tests (P K N : ℕ) := {c ∈ box P K N | c.b = 0}

variable {P K N : ℕ} {z : ℝ} {c : Center}

theorem tests_finite (P K N : ℕ) : (tests P K N).Finite :=
  (box_finite _ _ _).subset fun _ h => h.1

theorem rep_mem (h : c ∈ box P K N) : rep c ∈ tests P K N := ⟨h,rfl⟩

theorem rep_row (c : Center) (hz : 0 ≤ z) : (rep c).row z = c.row z :=
  words_eq ((rep c).atWeight z hz) (c.atWeight z hz) rfl rfl rfl rfl c.n c.hn

theorem rep_gap (c : Center) (hz : 0 ≤ z) : (rep c).gap z = c.gap z := by
  rw [Center.gap,rep_row c hz]
  rfl

theorem rep_contact (hz : 0 ≤ z) (hc : contact P K c z) : contact P K (rep c) z := by
  refine ⟨hc.1,?_,?_⟩
  · rw [rep_row c hz]
    exact hc.2.1
  rw [rep_gap c hz]
  exact hc.2.2

theorem rep_fails (hz : 0 ≤ z) (hc : fails P K c z) : fails P K (rep c) z := by
  refine ⟨hc.1,?_,?_⟩
  · rw [rep_row c hz]
    exact hc.2.1
  rw [rep_gap c hz]
  exact hc.2.2

theorem cuts_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    z ∈ cuts P K N ↔ ∃ c ∈ tests P K N, 0 ≤ z ∧ contact P K c z := by
  constructor
  · rintro ⟨hz,c,hn,hc⟩
    have hb := bounded_test c hp hk hc.1 hn hc.2.1 hc.2.2.le
    exact ⟨rep c,rep_mem hb,hz,rep_contact hz hc⟩
  rintro ⟨c,hm,hz,hc⟩
  exact ⟨hz,c,hm.1.2.1,hc⟩

theorem bounded_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hz : 0 ≤ z) :
    boundedFailure P K N z ↔ ∃ c ∈ tests P K N, fails P K c z := by
  constructor
  · rintro ⟨c,hn,hc⟩
    have hb := bounded_test c hp hk hc.1 hn hc.2.1 hc.2.2.le
    exact ⟨rep c,rep_mem hb,rep_fails hz hc⟩
  rintro ⟨c,hm,hc⟩
  exact ⟨c,hm.1.2.1,hc⟩

end Patterns.Weighted.LocalAxis
