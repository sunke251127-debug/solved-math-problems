import Patterns.AxisFlowTailSix

/-!
# A single condition for the low cutoffs

A starting width between six and 54 allows
cutoff 123, and larger widths use the integer
test. Both ranges have a uniform score ceiling
without any restriction on the weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

def lowRange (P K : ℕ) : Prop :=
  (6 ≤ P ∧ P ≤ 54 ∧ K ≤ 123) ∨
  (55 ≤ P ∧ (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)))

theorem lowRange.bounds (h : lowRange P K) : 1 ≤ P ∧ K ≤ 11555 := by
  rcases h with ⟨hp,_,hk⟩|⟨hp,ht⟩
  · omega
  have hp' : 1 ≤ P := by omega
  exact ⟨hp',(tail_size hp' le_rfl hp ht).1⟩

theorem lowRange.low (hp : 6 ≤ P) (hu : K ≤ 89) : lowRange P K := by
  rcases lt_or_ge P 55 with hw|hw
  · exact .inl ⟨hp,by omega,by omega⟩
  exact .inr ⟨hw,tail_low_test P hu⟩

theorem lowRange.strict (h : lowRange P K) (hk : 1 ≤ K) (hc : c.fits P K)
    (hh : 10^40 ≤ c.k) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference P K z < c.gap z := by
  have hp := h.bounds.1
  rcases h with ⟨hl,hw,hu⟩|⟨hw,ht⟩
  · exact six_all hp hw hk hu hc (hl.trans hc.1) hh hz hi
  exact tail_region hp hk ht hc (hw.trans hc.1)
    (le_trans (by norm_num : 1000000000000000000 ≤ (10:ℕ)^40) hh) hz hi

theorem lowRange.window (h : lowRange P K) (hk : 1 ≤ K) (hJ : 10^40 ≤ J+1) :
    valid P K = LongPattern.window P K J := by
  obtain ⟨hp,hu⟩ := h.bounds
  have hm := le_trans (by norm_num : 12000 ≤ (10:ℕ)^40) hJ
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  refine Set.Subset.antisymm (LongPattern.valid_subset hp hk hj) ?_
  intro z hz
  apply (valid_iff hp hk hz.1).mpr
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp hk hj hz.1).mp hz c hc hs hi
  exact (h.strict hk hc (hJ.trans hs) hz.1 hi).le

theorem lowRange.pieces (h : lowRange P K) (hk : 1 ≤ K) (hj : P < firstOddAtLeast K) :
    Pieces (fun z => z ∈ valid P K) := by
  obtain ⟨hp,hu⟩ := h.bounds
  rw [h.window hk (J:=10^40-1) (by norm_num)]
  apply LongPattern.window_pieces hp hk _ hj
  exact (odd_le_succ K).trans (le_trans (by omega : K+1 ≤ 11556) (by norm_num))

end Patterns.Weighted.AxisFlow
