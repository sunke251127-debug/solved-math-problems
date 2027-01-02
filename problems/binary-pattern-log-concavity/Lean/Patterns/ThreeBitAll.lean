import Patterns.ThreeBitBand
import Patterns.ThreeBitSharp
import Patterns.ThreeBitHigh

/-!
# The remaining quantifier at unrestricted scores

Eventual stability of the full set of minimizers is equivalent
to excluding high scores which tie or improve the proposed gap.
The analytic limit bound is one sufficient condition, not part
of the bounded-score theorem.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Joint LongPattern Filter Topology

variable {K : ℕ} {c : Center}

def AllChosen (K : ℕ) :=
  ∀ᶠ z : ℝ in atTop, ∀ c : Center, optimizer 1 K c z ↔ Chosen (firstOddAtLeast K) c

theorem of_above (hk : 2 ≤ K) (hc : Chosen (firstOddAtLeast K) c)
    (h : Above 1 K c.gap) : AllChosen K := by
  obtain ⟨J,hJ⟩ := h
  let j := firstOddAtLeast K
  have hj : j ≤ max j J := le_max_left _ _
  unfold AllChosen
  filter_upwards [selection hk hj hc,hJ] with z he hz e
  obtain ⟨hl,ha⟩ := he
  have hh : IsLeast (values 1 K z) (c.gap z) := by
    constructor
    · obtain ⟨d,hd,_,hb,hg⟩ := hl.1
      exact ⟨d,hd,hb,hg⟩
    rintro _ ⟨d,hd,hb,rfl⟩
    rcases le_or_gt d.k (max j J) with hi|hi
    · exact hl.2 ⟨d,hd,hi,hb,rfl⟩
    exact (hz d hd ((le_max_right _ _).trans_lt hi) hb).le
  rw [← ha e]
  constructor
  · rintro ⟨hf,hb,ho⟩
    have hu : e.k ≤ J := le_of_not_gt fun hi => (hz e hf hi hb).not_ge (ho.2 hh.1)
    exact ⟨hu.trans (le_max_right _ _),hf,hb,by rw [ho.unique hh]; exact hl⟩
  rintro ⟨_,hf,hb,ho⟩
  exact ⟨hf,hb,by rw [ho.unique hl]; exact hh⟩

theorem all_iff (hk : 2 ≤ K) (hc : Chosen (firstOddAtLeast K) c) :
    AllChosen K ↔ ¬EscapesBelow 1 K c.gap := by
  rw [← above_iff]
  refine ⟨?_,of_above hk hc⟩
  intro h
  unfold AllChosen at h
  refine ⟨firstOddAtLeast K,?_⟩
  filter_upwards [h] with z he d hd hi hb
  have hl := ((he c).mpr hc).2.2
  apply lt_of_le_of_ne (hl.2 ⟨d,hd,hb,rfl⟩)
  intro hh
  have hm : Chosen (firstOddAtLeast K) d := (he d).mp ⟨hd,hb,hh ▸ hl⟩
  unfold Chosen at hm
  exact hi.ne hm.2.2.2.1.symm

theorem all_of_estimate (hk : 2 ≤ K) (h : Recovery.Estimate 1 K) : AllChosen K := by
  have ho := firstOddAtLeast_odd K
  obtain ⟨c,hc⟩ := exists_at (firstOddAtLeast_pos K (by omega)) (best (firstOddAtLeast K))
  have he : Recovery.edge 1 < top (firstOddAtLeast K) := by
    simpa [Recovery.edge] using (margin (odd_min hk) ho).1
  exact of_above hk (c:=c) hc (above_of_estimate h (hc.limit ho) he)

theorem all_limit (hk : 2 ≤ K) (h : AllChosen K) :
    Tendsto (fun z : ℝ => -sInf (values 1 K z) / z) atTop (𝓝 (top (firstOddAtLeast K))) := by
  obtain ⟨c,hc⟩ := exists_at (firstOddAtLeast_pos K (by omega)) (best (firstOddAtLeast K))
  apply (hc.limit (firstOddAtLeast_odd K)).congr'
  unfold AllChosen at h
  filter_upwards [h] with z he
  rw [((he c).mpr hc).2.2.csInf_eq]

end Patterns.Weighted.ThreeBit
