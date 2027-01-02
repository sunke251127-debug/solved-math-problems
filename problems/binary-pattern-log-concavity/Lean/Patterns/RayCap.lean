import Patterns.RayBound

/-!
# A finite list on the whole first-order cap

Combine a compact interval with the final ray. The same table
covers the infimum and every finite tie on the cap. To decide validity
in the score band, only the cap test is needed outside that table.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LastShift Filter Topology Set

variable {P K J : ℕ}

theorem cap_retains (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) :
    ∃ N, ∀ z ∈ cap P K, Retains P K J N z := by
  obtain ⟨M,hM⟩ := eventually_retains hp hk J
  obtain ⟨U,hU⟩ := eventually_atTop.mp hM
  obtain ⟨N,hN⟩ := LongPattern.compact hp hk J (isCompact_Icc (a:=0) (b:=U))
  refine ⟨max N M,?_⟩
  intro z hz c hc hi
  rcases le_total z U with h|h
  · exact (hN z ⟨hz.1,h⟩ hz c hc hi).mono (le_max_left _ _)
  exact (hU z h c hc hi).mono (le_max_right _ _)

theorem cap_table (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ N, ∀ z ∈ cap P K, Complete P K J N z := by
  obtain ⟨N,hN⟩ := cap_retains hp hk J
  exact ⟨N,fun z hz => LastShift.complete hp hk hj hz.1 (hN z hz)⟩

theorem whole_axis (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hl : firstOddAtLeast K ≤ P) :
    ∃ N, ∀ z : ℝ, 0 ≤ z → Complete P K J N z := by
  obtain ⟨N,hN⟩ := cap_table hp hk hj
  rw [cap_unbounded hp hk hl] at hN
  exact ⟨N,hN⟩

theorem test (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ N, ∀ z, z ∈ LongPattern.window P K J ↔ WindowTest P K J N z := by
  obtain ⟨N,hN⟩ := cap_retains hp hk J
  exact ⟨N,fun z => window_test hp hk hj (hN z)⟩

theorem pieces (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    Pieces (fun z => z ∈ LongPattern.window P K J) := by
  obtain ⟨N,hN⟩ := test hp hk hj
  exact (test_pieces hp hk J N).congr fun z _ => (hN z).symm

end Patterns.Weighted.Ray
