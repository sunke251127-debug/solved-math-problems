import Patterns.AxisBandBoundary
import Patterns.AxisFamilies

/-!
# A contact minimizing the gap over every word length

Keep the orientation, both run lengths and the score fixed.
The cap and the reference always use the original cutoffs.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis LongPattern LastShift CriticalOrder Filter Set Topology

variable {P K J N : ℕ} {s : Side} {a b t z : ℝ} {c : Center}

def passes (P K : ℕ) (c : Center) := {z : ℝ | 0 ≤ z ∧ ColumnPass P K c z}

def Point (P K : ℕ) (s : Side) (z : ℝ) (c : Center) : Prop :=
  z ∈ cap P K ∧ ColumnPass P K c z ∧ Crossing P K s z c

theorem passes_closed (P K : ℕ) (c : Center) : IsClosed (passes P K c) := by
  apply isClosed_iff_frequently.mpr
  intro z h
  have hz : z ∈ Ici (0:ℝ) :=
    isClosed_iff_frequently.mp isClosed_Ici z (h.mono (fun _ hx => hx.1))
  refine ⟨hz,?_⟩
  intro n hn hi
  let d := resize c n hn
  change 0 < d.row z d.k at hi
  change reference P K z ≤ d.gap z
  by_contra! hg
  have hh := ((d.continuous_row _).continuousAt.eventually (lt_mem_nhds hi)).and
    ((d.gap_continuousAt hi).eventually_lt (reference_continuousAt P K hz) hg)
  obtain ⟨w,hw,hs,hl⟩ := (h.and_eventually hh).exists
  exact hl.not_ge (hw.2 n hn hs)

theorem Edge.point (h : Edge P K J s z c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) : Point P K s z c := by
  have hc := h.2.2.2.1
  refine ⟨window_cap hp hk hj h.1,?_,hc⟩
  exact fun n hn hi => (window_iff hp hk hj h.1.1).mp h.1 (resize c n hn) hc.1.1 h.2.1 hi

theorem Point.compare (h : Point P K s z c) (n : ℕ) (hn : 1 ≤ n)
    (hi : 0 < counts c z n c.k) : c.gap z ≤ trial c z n := by
  rw [h.2.2.1.2.2]
  exact h.2.1 n hn hi

theorem Point.arithmetic (h : Point P K s z c) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    IsAlgebraic ℚ z ∧ 1 < z :=
  ⟨h.2.2.1.algebraic hp hk h.1.1,h.2.2.1.above_one hp hk h.1.1⟩

theorem short_failure (h : Shortens P K c N z) (hf : ¬ColumnPass P K c z) :
    ∃ n ∈ Icc 1 N, 0 < counts c z n c.k ∧ trial c z n < reference P K z := by
  unfold ColumnPass at hf
  push Not at hf
  obtain ⟨n,hn,hi,hg⟩ := hf
  rcases le_or_gt n N with he|he
  · exact ⟨n,⟨hn,he⟩,hi,hg⟩
  obtain ⟨m,hm,hm',hb,hl⟩ := h n he hi hg.le
  exact ⟨m,⟨hm,hm'⟩,hb,(hl.elim le_of_lt fun hh => hh.1.le).trans_lt hg⟩

end Patterns.Weighted.AxisBand
