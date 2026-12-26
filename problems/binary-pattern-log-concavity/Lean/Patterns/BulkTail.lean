import Patterns.BulkMargin
import Patterns.IntegerSearchField

/-!
# A single high-score estimate suffices

The cutoff J is preserved by the integer search. The assumption
only asks for relative error 1/(max(9998,K+1)+2), on [1,U].
The whole range [0,U] is covered by the conclusion.
-/

noncomputable section
namespace Patterns.Density.Barrier
open Weighted Weighted.Axis Weighted.LocalAxis Weighted.IntegerSearch Set

def Tail (P K J : ℕ) (U : ℝ) : Prop :=
  ∀ z ∈ Icc 1 U, ∀ c : Center, c.fits P K → J < c.k → 0 < c.row z c.k →
    (1-room (level K))*bulk P z ≤ c.gap z

variable {P K J : ℕ} {z U : ℝ}

theorem higher (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Tail P K J U)
    (hr : Region P K ∨ U ≤ Peak.improved P) (hz : z ∈ Icc 0 U) :
    Higher P K J z (reference P K z) := by
  intro c hc hi hb
  rcases le_total z 1 with he|he
  · exact unit_strict hp hk ⟨hz.1,he⟩ c hc hb
  have hm := margin hp hk (zero_lt_one.trans_le he) (hr.imp_right (hz.2.trans ·))
  exact hm.trans_le (hs z ⟨he,hz.2⟩ c hc hi hb)

theorem solve (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : Tail P K J U)
    (hr : Region P K ∨ U ≤ Peak.improved P) (hz : z ∈ Icc 0 U) :
    Solves P K J U z := by
  obtain ⟨y,hy⟩ := tested_least P K J U z
  apply (full_iff hp hk hz.1 hz.2 hy).mpr
  intro c hc hi hb
  exact (hy.2 (mem_insert _ _)).trans_lt (higher hp hk hs hr hz c hc hi hb)

theorem uniform_search (hp : 1 ≤ P) (hk : 1 ≤ K) (hs : ScoreTail P K U)
    (hr : Region P K ∨ U ≤ Peak.improved P) :
    ∃ J, ∀ z ∈ Icc 0 U, Solves P K J U z := by
  obtain ⟨J,hJ⟩ := hs (level K)
  exact ⟨J,fun _ hz => solve hp hk hJ hr hz⟩

end Patterns.Density.Barrier
