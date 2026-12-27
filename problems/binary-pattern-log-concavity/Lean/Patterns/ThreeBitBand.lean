import Patterns.ThreeBitSelection
import Patterns.ThreeBitStrict

/-!
# The eventual value for every score band starting at P=1

The bound J is required to include the first retained odd
score. The answer no longer depends on J, though the starting
weight obtained here can still depend on J.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis LongPattern Filter Topology

variable {K J : ℕ} {c : Center}

theorem fit (h : Chosen (firstOddAtLeast K) c) (hj : firstOddAtLeast K ≤ J) :
    c.fits 1 K ∧ c.k ≤ J := by
  unfold Chosen at h
  exact ⟨⟨h.1.ge,(le_firstOddAtLeast K).trans_eq h.2.2.2.1.symm⟩,h.2.2.2.1.trans_le hj⟩

theorem selection (hk : 2 ≤ K) (hj : firstOddAtLeast K ≤ J) (hc : Chosen (firstOddAtLeast K) c) :
    ∀ᶠ z : ℝ in atTop, Selected 1 K J c (Chosen (firstOddAtLeast K)) z := by
  refine select le_rfl (by omega) hj (fit hc hj).2 (fails_late hk hc) ?_
    (fun _ he _ hn => other hk hc he hn)
  intro e he
  obtain ⟨ha,hb⟩ := fit he hj
  unfold Chosen at hc he
  exact ⟨ha,hb,fun _ hz => ⟨he.support hz,hc.same he hz.le⟩⟩

theorem winners (hk : 2 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, CriticalOrder.bandBest 1 K J c z ↔
      Chosen (firstOddAtLeast K) c := by
  obtain ⟨c,hc⟩ := exists_at (firstOddAtLeast_pos K (by omega)) (best (firstOddAtLeast K))
  exact (selection hk hj (c:=c) hc).mono fun _ h => h.2

theorem infimum (hk : 2 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hc : Chosen (firstOddAtLeast K) c) :
    ∀ᶠ z : ℝ in atTop, IsLeast (scores 1 K J z) (c.gap z) :=
  (selection hk hj hc).mono fun _ h => h.1

theorem limit (hk : 2 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    Tendsto (fun z : ℝ => -sInf (scores 1 K J z) / z) atTop
      (𝓝 (top (firstOddAtLeast K))) := by
  obtain ⟨c,hc⟩ := exists_at (firstOddAtLeast_pos K (by omega)) (best (firstOddAtLeast K))
  apply (hc.limit (firstOddAtLeast_odd K)).congr'
  filter_upwards [infimum hk hj (c:=c) hc] with z hz
  rw [hz.csInf_eq]

end Patterns.Weighted.ThreeBit
