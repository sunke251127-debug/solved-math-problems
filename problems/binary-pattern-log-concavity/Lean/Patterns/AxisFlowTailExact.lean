import Patterns.AxisFlowTailRegion
import Patterns.LongPatternWindow

/-!
# An exact global window at wide starting widths

The window works on the whole real axis, including
zero and the right end of the first-order cap.
If the cap is bounded the global test reduces
to a single finite list.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_exact (hp : 55 ≤ P) (hk : 1 ≤ K)
    (hr : (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)))
    (hJ : 1000000000000000000 ≤ J+1) :
    valid P K = LongPattern.window P K J := by
  have hp' : 1 ≤ P := by omega
  have hu := (tail_size hp' le_rfl hp hr).1
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  refine Set.Subset.antisymm (LongPattern.valid_subset hp' hk hj) ?_
  intro z hz
  apply (valid_iff hp' hk hz.1).mpr
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp' hk hj hz.1).mp hz c hc hs hi
  exact (tail_region hp' hk hr hc (hp.trans hc.1) (hJ.trans hs) hz.1 hi).le

theorem tail_low (hp : 55 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 89) :
    valid P K = LongPattern.window P K 999999999999999999 :=
  tail_exact hp hk (tail_low_test P hu) (by norm_num)

theorem tail_finite (hp : 55 ≤ P) (hk : 1 ≤ K)
    (hr : (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)))
    (hj : P < firstOddAtLeast K) :
    ∃ N, ∀ z, z ∈ valid P K ↔ LongPattern.WindowTest P K 999999999999999999 N z := by
  rw [tail_exact hp hk hr (J:=999999999999999999) (by norm_num)]
  have hp' : 1 ≤ P := by omega
  have hu := (tail_size hp' le_rfl hp hr).1
  exact LongPattern.test_global hp' hk ((odd_le_succ K).trans (by omega)) hj

theorem tail_pieces (hp : 55 ≤ P) (hk : 1 ≤ K)
    (hr : (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)))
    (hj : P < firstOddAtLeast K) :
    Pieces (fun z => z ∈ valid P K) := by
  obtain ⟨N,hN⟩ := tail_finite hp hk hr hj
  exact (LongPattern.test_pieces (P:=P) (by omega) hk 999999999999999999 N).congr
    fun z _ => (hN z).symm

end Patterns.Weighted.AxisFlow
