import Patterns.AxisFlowTailInitial

/-!
# A single unconditional score window for every starting width

A failed first-order test already has a witness
inside this window. The strict comparison only
needs to hold where the first-order test passes.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem initialRange.window (h : initialRange P K) (hk : 1 ≤ K) (hJ : 10^160 ≤ J+1) :
    valid P K = LongPattern.window P K J := by
  obtain ⟨hp,hu⟩ := h.bounds
  have hm := le_trans (by norm_num : 12000 ≤ (10:ℕ)^160) hJ
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  refine Set.Subset.antisymm (LongPattern.valid_subset hp hk hj) ?_
  intro z hz
  apply (valid_iff hp hk hz.1).mpr
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp hk hj hz.1).mp hz c hc hs hi
  exact (h.strict hk hc (hJ.trans hs) (LongPattern.window_cap hp hk hj hz) hi).le

theorem initialRange.pieces (h : initialRange P K) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K) :
    Pieces (fun z => z ∈ valid P K) := by
  obtain ⟨hp,hu⟩ := h.bounds
  rw [h.window hk (J:=10^160-1) (by norm_num)]
  apply LongPattern.window_pieces hp hk _ hj
  exact (odd_le_succ K).trans (le_trans (by omega : K+1 ≤ 11556) (by norm_num))


theorem low_window (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) :
    valid P K = LongPattern.window P K (10^160-1) :=
  (initialRange.low hp hu).window hk (by norm_num)

theorem initialRange.global_list (h : initialRange P K) (hk : 1 ≤ K)
    (hj : P < firstOddAtLeast K) :
    ∃ N, ∀ z, z ∈ valid P K ↔ LongPattern.WindowTest P K (10^160-1) N z := by
  obtain ⟨hp,hu⟩ := h.bounds
  rw [h.window hk (J:=10^160-1) (by norm_num)]
  apply LongPattern.test_global hp hk _ hj
  exact (odd_le_succ K).trans (le_trans (by omega : K+1 ≤ 11556) (by norm_num))

end Patterns.Weighted.AxisFlow
