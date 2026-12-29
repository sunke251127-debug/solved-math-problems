import Patterns.AxisFlowTailMiddle

/-!
# A finite list on every bounded interval

Take the score ceiling large compared with the
weight bound and then invoke finite retention.
If the first-order cap is bounded, the same list
tests the entire original validity set.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_interval (hp : 18 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hJ : 1000000000000000000 ≤ J+1) (hz : 0 ≤ z) (ht : z ≤ J) :
    z ∈ valid P K ↔ z ∈ LongPattern.window P K J := by
  have hp' : 1 ≤ P := by omega
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  refine ⟨fun h => LongPattern.valid_subset hp' hk hj h,fun h => (valid_iff hp' hk hz).mpr ?_⟩
  intro c hc hi
  rcases le_or_gt c.k J with hs|hs
  · exact (LongPattern.window_iff hp' hk hj hz).mp h c hc hs hi
  have hm : (1:ℝ) ≤ (c.p:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ c.p from c.hp))
  have ha : z/(c.p:ℝ)^2 ≤ 20000000*c.k := by
    apply (div_le_self hz hm).trans
    linarith only [ht,hz,show (J:ℝ) ≤ c.k from Nat.cast_le.mpr hs.le]
  exact (tail_eighteen hp' hw hk hu hc (hp.trans hc.1) (hJ.trans hs) hz ha hi).le

theorem tail_any_bound (hp : 18 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123) (t : ℝ) :
    ∃ J N, ∀ z ∈ Set.Icc (0:ℝ) t, z ∈ valid P K ↔ LongPattern.WindowTest P K J N z := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  let J := max n 1000000000000000000
  have hJ : 1000000000000000000 ≤ J := le_max_right _ _
  have ht : t ≤ (J:ℝ) := hn.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hj := (odd_le_succ K).trans (by omega : K+1 ≤ J)
  obtain ⟨N,hN⟩ := LongPattern.test_compact (P:=P) (by omega) hk hj
    (isCompact_Icc (a:=(0:ℝ)) (b:=t))
  exact ⟨J,N,fun z hz => (tail_interval hp hw hk hu (by omega : 1000000000000000000 ≤ J+1)
    hz.1 (hz.2.trans ht)).trans (hN z hz)⟩

theorem tail_global_list (hp : 18 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hj : P < firstOddAtLeast K) :
    ∃ J N, ∀ z, z ∈ valid P K ↔ LongPattern.WindowTest P K J N z := by
  have hp' : 1 ≤ P := by omega
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff hp' (firstOddAtLeast_pos K hk)).mpr hj
  obtain ⟨J,N,hN⟩ := tail_any_bound hp hw hk hu t
  have hc := cap_eq hp' hk ht he
  refine ⟨J,N,fun z => ?_⟩
  by_cases hz : z ∈ cap P K
  · rw [hc] at hz
    exact hN z hz
  exact iff_of_false (fun h => hz (valid_subset_cap hp' hk h)) (fun h => hz h.1)

theorem tail_global_pieces (hp : 18 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hj : P < firstOddAtLeast K) : Pieces (fun z => z ∈ valid P K) := by
  obtain ⟨J,N,hN⟩ := tail_global_list hp hw hk hu hj
  exact (LongPattern.test_pieces (P:=P) (by omega) hk J N).congr fun z _ => (hN z).symm

end Patterns.Weighted.AxisFlow
