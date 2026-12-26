import Patterns.LongPatternMinimum
import Patterns.LocalPieces

/-!
# Finite validity tests with a score ceiling

The test first asks for membership in the first-order cap. Within
the cap it only needs the finite list for the score band. Outside
the cap the first odd score already supplies violations.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Axis Joint LocalAxis Set

variable {P K J N : ℕ} {z : ℝ} {S : Set ℝ}

def WindowTest (P K J N : ℕ) (z : ℝ) :=
  z ∈ cap P K ∧ ∀ c ∈ list P K J N, ¬fails P K c z

theorem window_test (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (h : z ∈ cap P K → Retains P K J N z) :
    z ∈ window P K J ↔ WindowTest P K J N z := by
  constructor
  · intro hv
    refine ⟨window_cap hp hk hj hv,?_⟩
    intro c hc hf
    exact hf.2.2.not_ge ((window_iff hp hk hj hv.1).mp hv c hf.1 hc.2 hf.2.1)
  rintro ⟨hz,he⟩
  apply (window_iff hp hk hj hz.1).mpr
  intro c hc hi hb
  by_contra! hg
  obtain ⟨d,hd,hf⟩ := (h hz).detect (c:=c) hp hk hi ⟨hc,hb,hg⟩
  exact he d hd hf

theorem test_compact (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (hs : IsCompact S) :
    ∃ N, ∀ z ∈ S, z ∈ window P K J ↔ WindowTest P K J N z := by
  obtain ⟨N,hN⟩ := compact hp hk J hs
  exact ⟨N,fun z hz => window_test hp hk hj (hN z hz)⟩

theorem test_global (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hj' : P < firstOddAtLeast K) :
    ∃ N, ∀ z, z ∈ window P K J ↔ WindowTest P K J N z := by
  obtain ⟨N,hN⟩ := global hp hk J hj'
  exact ⟨N,fun z => window_test hp hk hj (hN z)⟩

theorem test_pieces (hp : 1 ≤ P) (hk : 1 ≤ K) (J N : ℕ) :
    Pieces (WindowTest P K J N) :=
  (cap_pieces hp hk).both (Pieces.all (list_finite P K J N)
    (p:=fun c z => ¬fails P K c z) fun c _ => (fails_pieces P K c).neg)

theorem window_pieces (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (hj' : P < firstOddAtLeast K) :
    Pieces (fun z => z ∈ window P K J) := by
  obtain ⟨N,hN⟩ := test_global hp hk hj hj'
  exact (test_pieces hp hk J N).congr fun z _ => (hN z).symm

theorem window_local (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hj : firstOddAtLeast K ≤ J) (U : ℝ) (hu : IsAlgebraic ℚ U) :
    Pieces (fun z => z ≤ U ∧ z ∈ window P K J) := by
  obtain ⟨N,hN⟩ := test_compact hp hk hj (isCompact_Icc (a:=0) (b:=U))
  exact ((upper_pieces hu).both (test_pieces hp hk J N)).congr
    fun z hz => and_congr_right fun he => (hN z ⟨hz.le,he⟩).symm

end Patterns.Weighted.LongPattern
