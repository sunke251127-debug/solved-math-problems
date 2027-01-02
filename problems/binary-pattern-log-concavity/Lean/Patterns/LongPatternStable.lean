import Patterns.LongPatternWindow

/-!
# A finite validity test is equivalent to stabilization in score

Over any compact weight set, a single score cutoff for validity
is equivalent to a single word-length cutoff inside the cap.
When j > P, this equivalence holds on the full axis.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Set

def Stabilizes (P K : ℕ) (S : Set ℝ) :=
  ∃ J ≥ firstOddAtLeast K, ∀ z ∈ S, z ∈ valid P K ↔ z ∈ window P K J

variable {P K J N : ℕ} {S : Set ℝ} {z : ℝ}

theorem window_anti (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hl : J ≤ N) : window P K N ⊆ window P K J := by
  intro z hz
  exact (window_iff hp hk hj hz.1).mpr fun c hc hi =>
    (window_iff hp hk (hj.trans hl) hz.1).mp hz c hc (hi.trans hl)

theorem Stabilizes.tail (h : Stabilizes P K S) (hp : 1 ≤ P) (hk : 1 ≤ K) :
    ∃ J ≥ firstOddAtLeast K, ∀ L ≥ J, ∀ z ∈ S, z ∈ valid P K ↔ z ∈ window P K L := by
  obtain ⟨J,hj,he⟩ := h
  exact ⟨J,hj,fun _ hl z hz =>
    ⟨fun hv => valid_subset hp hk (hj.trans hl) hv,
      fun hv => (he z hz).mpr (window_anti hp hk hj hl hv)⟩⟩

theorem stabilizes_of_table (hp : 1 ≤ P) (hk : 1 ≤ K) (h : Table P K N S) :
    Stabilizes P K S := by
  let J := max (firstOddAtLeast K) (2*N)
  have hj : firstOddAtLeast K ≤ J := le_max_left _ _
  refine ⟨J,hj,?_⟩
  intro z hz
  refine ⟨fun hv => valid_subset hp hk hj hv,?_⟩
  intro hv
  refine (h z hz).mpr ⟨window_cap hp hk hj hv,?_⟩
  rintro ⟨c,hn,hf⟩
  have hi := score_le c hf.2.1
  have hj' : c.k ≤ J := (show c.k ≤ 2*N by omega).trans (le_max_right _ _)
  exact hf.2.2.not_ge ((window_iff hp hk hj hv.1).mp hv c hf.1 hj' hf.2.1)

theorem table_of_test (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hv : ∀ z ∈ S, z ∈ valid P K ↔ z ∈ window P K J)
    (he : ∀ z ∈ S, z ∈ window P K J ↔ WindowTest P K J N z) : Table P K N S := by
  intro z hz
  apply (checks_iff hp hk).mp
  intro ht hx
  by_contra hn
  apply hx
  apply (hv z hz).mpr
  apply (he z hz).mpr
  exact ⟨ht,fun c hc hf => hn ⟨c,hc.1.2.1,hf⟩⟩

theorem compact_iff_table (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : IsCompact S) :
    Stabilizes P K S ↔ ∃ N, Table P K N S := by
  refine ⟨?_,fun ⟨_,h⟩ => stabilizes_of_table hp hk h⟩
  rintro ⟨J,hj,h⟩
  obtain ⟨N,hN⟩ := test_compact hp hk hj hs
  exact ⟨N,table_of_test hp hk h hN⟩

theorem detects_iff (hp : 1 ≤ P) (hk : 1 ≤ K) :
    DetectsBoth P K ↔ ∀ S : Set ℝ, IsCompact S → Stabilizes P K S := by
  rw [LocalAxis.compact_iff hp hk]
  exact forall_congr' fun _ => forall_congr' fun hs => (compact_iff_table hp hk hs).symm

theorem global_iff_table (hp : 1 ≤ P) (hk : 1 ≤ K) (hj' : P < firstOddAtLeast K) :
    Stabilizes P K univ ↔ ∃ N, Table P K N univ := by
  refine ⟨?_,fun ⟨_,h⟩ => stabilizes_of_table hp hk h⟩
  rintro ⟨J,hj,h⟩
  obtain ⟨N,hN⟩ := test_global hp hk hj hj'
  exact ⟨N,table_of_test hp hk h (fun z _ => hN z)⟩

end Patterns.Weighted.LongPattern
